#include "llvm/Pass.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Support/raw_ostream.h"
#include <algorithm>
#include <unordered_set>
#include <vector>

using namespace llvm;

namespace {
  struct OurSinkPass : public FunctionPass {
    static char ID;
    OurSinkPass() : FunctionPass(ID) {}

    // blocks in which the instruction is used
    std::vector<BasicBlock*> Occurrences;
    LoopInfo *LI;

    void getAnalysisUsage(AnalysisUsage &AU) const override {
      AU.addRequired<LoopInfoWrapperPass>();
      // we only move and clone instructions, the CFG stays the same
      AU.setPreservesCFG();
    }

    bool SafeToSink(Instruction *I){
      // instructions that access memory or have side effects
      // could change the behavior of the program if moved
      return !(I->isTerminator() || isa<PHINode>(I) || isa<AllocaInst>(I) ||
               isa<CallInst>(I) || I->isEHPad() ||
               I->mayReadOrWriteMemory() || I->mayHaveSideEffects());
    }

    // The block in which a use actually happens. A PHI node reads its value
    // on the incoming edge, so that use belongs to the incoming block.
    BasicBlock *getUseBlock(Use &U){
      Instruction *UI = cast<Instruction>(U.getUser());
      if (PHINode *PN = dyn_cast<PHINode>(UI)){
        return PN->getIncomingBlock(U);
      }
      return UI->getParent();
    }

    // Collects the blocks in which this instruction is used.
    // Returns false if some use prevents sinking.
    bool getUsedBlocks(Instruction *I){
      std::unordered_set<BasicBlock*> exists;
      BasicBlock *ParentBB = I->getParent();

      for (Use &U : I->uses()){
        BasicBlock *UseBB = getUseBlock(U);

        // the value is needed in the parent block (or on an edge leaving it),
        // or nothing can be inserted into the block (catchswitch)
        if (UseBB == ParentBB || UseBB->getTerminator()->isEHPad()){
          return false;
        }

        if (exists.insert(UseBB).second){
          Occurrences.push_back(UseBB);
        }
      }
      return true;
    }

    // true if moving from BB to Target would put the instruction into a loop
    bool entersLoop(BasicBlock *BB, BasicBlock *Target){
      Loop *L = LI->getLoopFor(Target);
      return L && !L->contains(BB);
    }

    // Returns the instruction in BB before which I should be placed:
    // the first non-PHI user, or the terminator if there is none
    // (the value is only passed to a PHI node in a successor).
    Instruction *findInsertionPoint(Instruction *I, BasicBlock *BB){
      Instruction *InsertPoint = BB->getTerminator();
      for (User *U : I->users()){
        Instruction *UI = cast<Instruction>(U);
        if (!isa<PHINode>(UI) && UI->getParent() == BB &&
            UI->comesBefore(InsertPoint)){
          InsertPoint = UI;
        }
      }
      return InsertPoint;
    }

    bool sinking(BasicBlock *BB){
      bool sunk = false;

      std::vector<Instruction*> InstructionsToSink;
      for (Instruction &I : *BB){
        if (SafeToSink(&I)){
          InstructionsToSink.push_back(&I);
        }
      }

      // iterate backwards because of dependencies between instructions
      std::reverse(InstructionsToSink.begin(), InstructionsToSink.end());

      for (Instruction *I : InstructionsToSink){
        Occurrences.clear();
        if (!getUsedBlocks(I) || Occurrences.empty()){
          continue;
        }

        // heuristic: limit code growth caused by cloning
        if (Occurrences.size() > 3){
          continue;
        }

        // do not sink into a loop
        if (std::any_of(Occurrences.begin(), Occurrences.end(),
                        [&](BasicBlock *T){ return entersLoop(BB, T); })){
          continue;
        }

        // place a clone in every target block except the last one
        for (size_t i = 0; i + 1 < Occurrences.size(); i++){
          BasicBlock *Target = Occurrences[i];
          Instruction *Clone = I->clone();
          Clone->setName(I->getName());
          Clone->insertBefore(findInsertionPoint(I, Target));

          // uses in this block now refer to the clone
          I->replaceUsesWithIf(Clone, [&](Use &U){
            return getUseBlock(U) == Target;
          });
        }

        // the original goes to the last target block
        I->moveBefore(findInsertionPoint(I, Occurrences.back()));
        sunk = true;
      }

      return sunk;
    }

    bool runOnFunction(Function &F) override {
      LI = &getAnalysis<LoopInfoWrapperPass>().getLoopInfo();

      bool Changed = false;
      for (BasicBlock &BB : F){
        Changed |= sinking(&BB);
      }
      return Changed;
    }
  };
}

char OurSinkPass::ID = 0;
static RegisterPass<OurSinkPass> X("our-sink", "Our simple implementation of SINK",
                                   false, false);
