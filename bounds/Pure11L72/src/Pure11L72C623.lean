import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228468 : CertTree := (.conflictDup 2 4 6 10)
theorem t228468_ok : checkTreeNode 11 72 17 [1,2,16,9,5,10,8,4,7,6] [] [] t228468 = true := by
  decide +kernel
def t228467 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228467_ok : checkTreeNode 11 72 17 [1,2,0,9,5,10,8,4,7,6] [16] [] t228467 = true := by
  decide +kernel
def t225842 : CertTree := (.conflictDup 1 4 5 8)
theorem t225842_ok : checkTreeNode 11 72 16 [1,2,15,6,8,10,9,4,7,5] [] [] t225842 = true := by
  decide +kernel
def t225841 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t225841_ok : checkTreeNode 11 72 16 [1,2,0,6,8,10,9,4,7,5] [15] [] t225841 = true := by
  decide +kernel
def t225840 : CertTree := (.branch false t228467 [(2,t228468)])
theorem t225840_ok : checkTreeNode 11 72 16 [1,2,0,9,5,10,8,4,7,6] [] [] t225840 = true := by
  dsimp only [t225840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228467_ok,t228468_ok]
  decide +kernel
def t220374 : CertTree := (.branch false t225841 [(2,t225842)])
theorem t220374_ok : checkTreeNode 11 72 15 [1,2,0,6,8,10,9,4,7,5] [] [] t220374 = true := by
  dsimp only [t220374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225841_ok,t225842_ok]
  decide +kernel
def t220373 : CertTree := (.advance 4 6 t225840)
theorem t220373_ok : checkTreeNode 11 72 15 [1,2,0,9,5,10,8,4,7,6] [] [] t220373 = true := by
  dsimp only [t220373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225840_ok]
  decide +kernel
def t220372 : CertTree := (.conflictDup 5 8 8 10)
theorem t220372_ok : checkTreeNode 11 72 15 [1,2,8,0,5,7,9,4,14,6] [] [] t220372 = true := by
  decide +kernel
def t220371 : CertTree := (.conflictDup 0 4 4 8)
theorem t220371_ok : checkTreeNode 11 72 15 [1,2,8,14,5,7,9,4,0,6] [] [] t220371 = true := by
  decide +kernel
def t220370 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220370_ok : checkTreeNode 11 72 15 [1,2,8,0,5,7,9,4,0,6] [14] [] t220370 = true := by
  decide +kernel
def t220369 : CertTree := (.conflictDup 2 4 7 10)
theorem t220369_ok : checkTreeNode 11 72 15 [1,2,7,14,5,8,12,4,11,6] [] [] t220369 = true := by
  decide +kernel
def t220368 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220368_ok : checkTreeNode 11 72 15 [1,2,7,0,5,8,12,4,11,6] [14] [] t220368 = true := by
  decide +kernel
def t220367 : CertTree := (.conflictDup 3 6 6 9)
theorem t220367_ok : checkTreeNode 11 72 15 [1,2,7,14,5,8,11,4,12,6] [] [] t220367 = true := by
  decide +kernel
def t220366 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220366_ok : checkTreeNode 11 72 15 [1,2,7,0,5,8,11,4,12,6] [14] [] t220366 = true := by
  decide +kernel
def t207784 : CertTree := (.conflictDup 0 3 7 10)
theorem t207784_ok : checkTreeNode 11 72 14 [1,2,13,6,9,8,10,4,7,5] [] [] t207784 = true := by
  decide +kernel
def t207783 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207783_ok : checkTreeNode 11 72 14 [1,2,0,6,9,8,10,4,7,5] [13] [] t207783 = true := by
  decide +kernel
def t207782 : CertTree := (.advance 3 5 t220374)
theorem t207782_ok : checkTreeNode 11 72 14 [1,2,0,6,8,10,9,4,7,5] [] [] t207782 = true := by
  dsimp only [t207782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220374_ok]
  decide +kernel
def t207781 : CertTree := (.conflictDup 2 4 7 10)
theorem t207781_ok : checkTreeNode 11 72 14 [1,2,6,13,7,11,12,4,10,5] [] [] t207781 = true := by
  decide +kernel
def t207780 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207780_ok : checkTreeNode 11 72 14 [1,2,6,0,7,11,12,4,10,5] [13] [] t207780 = true := by
  decide +kernel
def t207779 : CertTree := (.conflictDup 3 5 7 10)
theorem t207779_ok : checkTreeNode 11 72 14 [1,2,6,13,7,12,10,4,11,5] [] [] t207779 = true := by
  decide +kernel
def t207778 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207778_ok : checkTreeNode 11 72 14 [1,2,6,0,7,12,10,4,11,5] [13] [] t207778 = true := by
  decide +kernel
def t207769 : CertTree := (.advance 3 5 t220373)
theorem t207769_ok : checkTreeNode 11 72 14 [1,2,0,9,5,10,8,4,7,6] [] [] t207769 = true := by
  dsimp only [t207769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220373_ok]
  decide +kernel
def t207768 : CertTree := (.branch false t220370 [(3,t220371),(8,t220372)])
theorem t207768_ok : checkTreeNode 11 72 14 [1,2,8,0,5,7,9,4,0,6] [] [] t207768 = true := by
  dsimp only [t207768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220370_ok,t220371_ok,t220372_ok]
  decide +kernel
def t207767 : CertTree := (.conflictDup 5 7 7 10)
theorem t207767_ok : checkTreeNode 11 72 14 [1,2,7,0,5,13,8,4,11,6] [] [] t207767 = true := by
  decide +kernel
def t207766 : CertTree := (.conflictDup 0 4 6 9)
theorem t207766_ok : checkTreeNode 11 72 14 [1,2,7,13,5,0,8,4,11,6] [] [] t207766 = true := by
  decide +kernel
def t207765 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207765_ok : checkTreeNode 11 72 14 [1,2,7,0,5,0,8,4,11,6] [13] [] t207765 = true := by
  decide +kernel
def t207764 : CertTree := (.conflictDup 5 7 8 10)
theorem t207764_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,8,4,13,6] [] [] t207764 = true := by
  decide +kernel
def t207763 : CertTree := (.conflictDup 0 4 5 8)
theorem t207763_ok : checkTreeNode 11 72 14 [1,2,7,13,5,11,8,4,0,6] [] [] t207763 = true := by
  decide +kernel
def t207762 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207762_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,8,4,0,6] [13] [] t207762 = true := by
  decide +kernel
def t207761 : CertTree := (.branch false t220368 [(3,t220369)])
theorem t207761_ok : checkTreeNode 11 72 14 [1,2,7,0,5,8,12,4,11,6] [] [] t207761 = true := by
  dsimp only [t207761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220368_ok,t220369_ok]
  decide +kernel
def t207760 : CertTree := (.branch false t220366 [(3,t220367)])
theorem t207760_ok : checkTreeNode 11 72 14 [1,2,7,0,5,8,11,4,12,6] [] [] t207760 = true := by
  dsimp only [t207760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220366_ok,t220367_ok]
  decide +kernel
def t183697 : CertTree := (.branch false t207783 [(2,t207784)])
theorem t183697_ok : checkTreeNode 11 72 13 [1,2,0,6,9,8,10,4,7,5] [] [] t183697 = true := by
  dsimp only [t183697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207783_ok,t207784_ok]
  decide +kernel
def t183696 : CertTree := (.advance 6 8 t207782)
theorem t183696_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,9,4,7,5] [] [] t183696 = true := by
  dsimp only [t183696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207782_ok]
  decide +kernel
def t183695 : CertTree := (.conflictDup 5 7 7 10)
theorem t183695_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,12,4,10,5] [] [] t183695 = true := by
  decide +kernel
def t183694 : CertTree := (.conflictDup 2 4 4 6)
theorem t183694_ok : checkTreeNode 11 72 13 [1,2,6,12,11,7,0,4,10,5] [] [] t183694 = true := by
  decide +kernel
def t183693 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t183693_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,0,4,10,5] [12] [] t183693 = true := by
  decide +kernel
def t183692 : CertTree := (.conflictDup 5 7 8 10)
theorem t183692_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,10,4,12,5] [] [] t183692 = true := by
  decide +kernel
def t183691 : CertTree := (.conflictDup 0 4 5 8)
theorem t183691_ok : checkTreeNode 11 72 13 [1,2,6,12,11,7,10,4,0,5] [] [] t183691 = true := by
  decide +kernel
def t183690 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183690_ok : checkTreeNode 11 72 13 [1,2,6,0,11,7,10,4,0,5] [12] [] t183690 = true := by
  decide +kernel
def t183689 : CertTree := (.conflictDup 6 8 8 10)
theorem t183689_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,12,4,11,5] [] [] t183689 = true := by
  decide +kernel
def t183688 : CertTree := (.conflictDup 1 4 7 10)
theorem t183688_ok : checkTreeNode 11 72 13 [1,2,6,12,10,7,0,4,11,5] [] [] t183688 = true := by
  decide +kernel
def t183687 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t183687_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,0,4,11,5] [12] [] t183687 = true := by
  decide +kernel
def t183686 : CertTree := (.conflictDup 4 6 8 10)
theorem t183686_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,11,4,12,5] [] [] t183686 = true := by
  decide +kernel
def t183685 : CertTree := (.conflictDup 3 5 5 8)
theorem t183685_ok : checkTreeNode 11 72 13 [1,2,6,12,10,7,11,4,0,5] [] [] t183685 = true := by
  decide +kernel
def t183684 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183684_ok : checkTreeNode 11 72 13 [1,2,6,0,10,7,11,4,0,5] [12] [] t183684 = true := by
  decide +kernel
def t183683 : CertTree := (.branch false t207780 [(3,t207781)])
theorem t183683_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,12,4,10,5] [] [] t183683 = true := by
  dsimp only [t183683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207780_ok,t207781_ok]
  decide +kernel
def t183682 : CertTree := (.conflictDup 3 5 7 10)
theorem t183682_ok : checkTreeNode 11 72 13 [1,2,6,12,7,11,0,4,10,5] [] [] t183682 = true := by
  decide +kernel
def t183681 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t183681_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,0,4,10,5] [12] [] t183681 = true := by
  decide +kernel
def t183680 : CertTree := (.branch false t207778 [(3,t207779)])
theorem t183680_ok : checkTreeNode 11 72 13 [1,2,6,0,7,12,10,4,11,5] [] [] t183680 = true := by
  dsimp only [t183680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207778_ok,t207779_ok]
  decide +kernel
def t183679 : CertTree := (.conflictDup 1 4 7 10)
theorem t183679_ok : checkTreeNode 11 72 13 [1,2,6,12,7,0,10,4,11,5] [] [] t183679 = true := by
  decide +kernel
def t183678 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183678_ok : checkTreeNode 11 72 13 [1,2,6,0,7,0,10,4,11,5] [12] [] t183678 = true := by
  decide +kernel
def t183677 : CertTree := (.conflictDup 5 7 7 10)
theorem t183677_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,10,4,12,5] [] [] t183677 = true := by
  decide +kernel
def t183676 : CertTree := (.conflictDup 2 5 5 8)
theorem t183676_ok : checkTreeNode 11 72 13 [1,2,6,12,7,11,10,4,0,5] [] [] t183676 = true := by
  decide +kernel
def t183675 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183675_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,10,4,0,5] [12] [] t183675 = true := by
  decide +kernel
def t183674 : CertTree := (.conflictDup 2 4 8 10)
theorem t183674_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,10,4,12,5] [] [] t183674 = true := by
  decide +kernel
def t183673 : CertTree := (.conflictDup 1 5 5 8)
theorem t183673_ok : checkTreeNode 11 72 13 [1,2,6,11,7,12,10,4,0,5] [] [] t183673 = true := by
  decide +kernel
def t183672 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t183672_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,10,4,0,5] [12] [] t183672 = true := by
  decide +kernel
def t183671 : CertTree := (.conflictDup 6 8 8 10)
theorem t183671_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,12,4,11,5] [] [] t183671 = true := by
  decide +kernel
def t183670 : CertTree := (.conflictDup 1 4 7 10)
theorem t183670_ok : checkTreeNode 11 72 13 [1,2,6,12,7,10,0,4,11,5] [] [] t183670 = true := by
  decide +kernel
def t183669 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t183669_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,0,4,11,5] [12] [] t183669 = true := by
  decide +kernel
def t183668 : CertTree := (.conflictDup 4 6 8 10)
theorem t183668_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,11,4,12,5] [] [] t183668 = true := by
  decide +kernel
def t183667 : CertTree := (.conflictDup 2 5 5 8)
theorem t183667_ok : checkTreeNode 11 72 13 [1,2,6,12,7,10,11,4,0,5] [] [] t183667 = true := by
  decide +kernel
def t183666 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183666_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,11,4,0,5] [12] [] t183666 = true := by
  decide +kernel
def t183636 : CertTree := (.advance 8 10 t207769)
theorem t183636_ok : checkTreeNode 11 72 13 [1,2,0,9,5,10,8,4,7,6] [] [] t183636 = true := by
  dsimp only [t183636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207769_ok]
  decide +kernel
def t183635 : CertTree := (.advance 6 8 t207768)
theorem t183635_ok : checkTreeNode 11 72 13 [1,2,8,0,5,7,9,4,0,6] [] [] t183635 = true := by
  dsimp only [t183635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207768_ok]
  decide +kernel
def t183634 : CertTree := (.branch false t207765 [(3,t207766),(5,t207767)])
theorem t183634_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,8,4,11,6] [] [] t183634 = true := by
  dsimp only [t183634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207765_ok,t207766_ok,t207767_ok]
  decide +kernel
def t183633 : CertTree := (.branch false t207762 [(3,t207763),(8,t207764)])
theorem t183633_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,8,4,0,6] [] [] t183633 = true := by
  dsimp only [t183633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207762_ok,t207763_ok,t207764_ok]
  decide +kernel
def t183632 : CertTree := (.advance 4 6 t207761)
theorem t183632_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,12,4,11,6] [] [] t183632 = true := by
  dsimp only [t183632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207761_ok]
  decide +kernel
def t183631 : CertTree := (.conflictDup 3 5 8 10)
theorem t183631_ok : checkTreeNode 11 72 13 [1,2,7,12,5,8,0,4,11,6] [] [] t183631 = true := by
  decide +kernel
def t183630 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t183630_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,0,4,11,6] [12] [] t183630 = true := by
  decide +kernel
def t183629 : CertTree := (.advance 4 6 t207760)
theorem t183629_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,11,4,12,6] [] [] t183629 = true := by
  dsimp only [t183629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207760_ok]
  decide +kernel
def t183628 : CertTree := (.conflictDup 2 4 5 7)
theorem t183628_ok : checkTreeNode 11 72 13 [1,2,7,12,5,8,11,4,0,6] [] [] t183628 = true := by
  decide +kernel
def t183627 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183627_ok : checkTreeNode 11 72 13 [1,2,7,0,5,8,11,4,0,6] [12] [] t183627 = true := by
  decide +kernel
def t151389 : CertTree := (.advance 8 10 t183697)
theorem t151389_ok : checkTreeNode 11 72 12 [1,2,0,6,9,8,10,4,7,5] [] [] t151389 = true := by
  dsimp only [t151389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183697_ok]
  decide +kernel
def t151388 : CertTree := (.advance 8 10 t183696)
theorem t151388_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,9,4,7,5] [] [] t151388 = true := by
  dsimp only [t151388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183696_ok]
  decide +kernel
def t151387 : CertTree := (.conflictDup 0 3 8 10)
theorem t151387_ok : checkTreeNode 11 72 12 [1,2,11,6,10,7,8,4,9,5] [] [] t151387 = true := by
  decide +kernel
def t151386 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t151386_ok : checkTreeNode 11 72 12 [1,2,0,6,10,7,8,4,9,5] [11] [] t151386 = true := by
  decide +kernel
def t151385 : CertTree := (.conflictDup 6 8 8 10)
theorem t151385_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,11,4,10,5] [] [] t151385 = true := by
  decide +kernel
def t151384 : CertTree := (.branch false t183693 [(3,t183694),(6,t183695)])
theorem t151384_ok : checkTreeNode 11 72 12 [1,2,6,0,11,7,0,4,10,5] [] [] t151384 = true := by
  dsimp only [t151384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183693_ok,t183694_ok,t183695_ok]
  decide +kernel
def t151383 : CertTree := (.conflictDup 1 4 7 10)
theorem t151383_ok : checkTreeNode 11 72 12 [1,2,6,11,0,7,0,4,10,5] [] [] t151383 = true := by
  decide +kernel
def t151382 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t151382_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,0,4,10,5] [11] [] t151382 = true := by
  decide +kernel
def t151381 : CertTree := (.dual 10000 [(1667,p 0x1a48841842082102),(1666,p 0x6922106)] [])
theorem t151381_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,10,4,11,5] [] [] t151381 = true := by
  decide +kernel
def t151380 : CertTree := (.branch false t183690 [(3,t183691),(8,t183692)])
theorem t151380_ok : checkTreeNode 11 72 12 [1,2,6,0,11,7,10,4,0,5] [] [] t151380 = true := by
  dsimp only [t151380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183690_ok,t183691_ok,t183692_ok]
  decide +kernel
def t151379 : CertTree := (.conflictDup 2 4 5 7)
theorem t151379_ok : checkTreeNode 11 72 12 [1,2,6,11,0,7,10,4,0,5] [] [] t151379 = true := by
  decide +kernel
def t151378 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t151378_ok : checkTreeNode 11 72 12 [1,2,6,0,0,7,10,4,0,5] [11] [] t151378 = true := by
  decide +kernel
def t151377 : CertTree := (.branch false t183687 [(3,t183688),(6,t183689)])
theorem t151377_ok : checkTreeNode 11 72 12 [1,2,6,0,10,7,0,4,11,5] [] [] t151377 = true := by
  dsimp only [t151377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183687_ok,t183688_ok,t183689_ok]
  decide +kernel
def t151376 : CertTree := (.branch false t183684 [(3,t183685),(8,t183686)])
theorem t151376_ok : checkTreeNode 11 72 12 [1,2,6,0,10,7,11,4,0,5] [] [] t151376 = true := by
  dsimp only [t151376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183684_ok,t183685_ok,t183686_ok]
  decide +kernel
def t151375 : CertTree := (.conflictDup 2 4 4 6)
theorem t151375_ok : checkTreeNode 11 72 12 [1,2,6,11,10,7,0,4,0,5] [] [] t151375 = true := by
  decide +kernel
def t151374 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151374_ok : checkTreeNode 11 72 12 [1,2,6,0,10,7,0,4,0,5] [11] [] t151374 = true := by
  decide +kernel
def t151373 : CertTree := (.conflictDup 6 8 8 10)
theorem t151373_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,11,4,10,5] [] [] t151373 = true := by
  decide +kernel
def t151372 : CertTree := (.branch false t183681 [(3,t183682),(6,t183683)])
theorem t151372_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,0,4,10,5] [] [] t151372 = true := by
  dsimp only [t151372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183681_ok,t183682_ok,t183683_ok]
  decide +kernel
def t151371 : CertTree := (.conflictDup 1 4 7 10)
theorem t151371_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,0,4,10,5] [] [] t151371 = true := by
  decide +kernel
def t151370 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t151370_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,0,4,10,5] [11] [] t151370 = true := by
  decide +kernel
def t151369 : CertTree := (.branch false t183678 [(3,t183679),(5,t183680)])
theorem t151369_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,10,4,11,5] [] [] t151369 = true := by
  dsimp only [t151369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183678_ok,t183679_ok,t183680_ok]
  decide +kernel
def t151368 : CertTree := (.branch false t183675 [(3,t183676),(8,t183677)])
theorem t151368_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,10,4,0,5] [] [] t151368 = true := by
  dsimp only [t151368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183675_ok,t183676_ok,t183677_ok]
  decide +kernel
def t151367 : CertTree := (.branch false t183672 [(5,t183673),(8,t183674)])
theorem t151367_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,10,4,0,5] [] [] t151367 = true := by
  dsimp only [t151367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183672_ok,t183673_ok,t183674_ok]
  decide +kernel
def t151366 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t151366_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,10,4,0,5] [11] [] t151366 = true := by
  decide +kernel
def t151365 : CertTree := (.branch false t183669 [(3,t183670),(6,t183671)])
theorem t151365_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,0,4,11,5] [] [] t151365 = true := by
  dsimp only [t151365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183669_ok,t183670_ok,t183671_ok]
  decide +kernel
def t151364 : CertTree := (.branch false t183666 [(3,t183667),(8,t183668)])
theorem t151364_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,11,4,0,5] [] [] t151364 = true := by
  dsimp only [t151364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183666_ok,t183667_ok,t183668_ok]
  decide +kernel
def t151363 : CertTree := (.conflictDup 2 4 4 6)
theorem t151363_ok : checkTreeNode 11 72 12 [1,2,6,11,7,10,0,4,0,5] [] [] t151363 = true := by
  decide +kernel
def t151362 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151362_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,0,4,0,5] [11] [] t151362 = true := by
  decide +kernel
def t151302 : CertTree := (.advance 6 8 t183636)
theorem t151302_ok : checkTreeNode 11 72 12 [1,2,0,9,5,10,8,4,7,6] [] [] t151302 = true := by
  dsimp only [t151302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183636_ok]
  decide +kernel
def t151301 : CertTree := (.advance 4 6 t183635)
theorem t151301_ok : checkTreeNode 11 72 12 [1,2,8,0,5,7,9,4,0,6] [] [] t151301 = true := by
  dsimp only [t151301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183635_ok]
  decide +kernel
def t151300 : CertTree := (.advance 6 8 t183634)
theorem t151300_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,8,4,11,6] [] [] t151300 = true := by
  dsimp only [t151300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183634_ok]
  decide +kernel
def t151299 : CertTree := (.advance 6 8 t183633)
theorem t151299_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,8,4,0,6] [] [] t151299 = true := by
  dsimp only [t151299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183633_ok]
  decide +kernel
def t151298 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t151298_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,8,4,0,6] [] [] t151298 = true := by
  decide +kernel
def t151297 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t151297_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,8,4,0,6] [11] [] t151297 = true := by
  decide +kernel
def t151296 : CertTree := (.branch false t183630 [(3,t183631),(6,t183632)])
theorem t151296_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,0,4,11,6] [] [] t151296 = true := by
  dsimp only [t151296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183630_ok,t183631_ok,t183632_ok]
  decide +kernel
def t151295 : CertTree := (.branch false t183627 [(3,t183628),(8,t183629)])
theorem t151295_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,11,4,0,6] [] [] t151295 = true := by
  dsimp only [t151295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183627_ok,t183628_ok,t183629_ok]
  decide +kernel
def t151294 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t151294_ok : checkTreeNode 11 72 12 [1,2,7,11,5,8,0,4,0,6] [] [] t151294 = true := by
  decide +kernel
def t151293 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151293_ok : checkTreeNode 11 72 12 [1,2,7,0,5,8,0,4,0,6] [11] [] t151293 = true := by
  decide +kernel
def t113035 : CertTree := (.conflictDup 3 5 7 10)
theorem t113035_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,9,4,7,5] [] [] t113035 = true := by
  decide +kernel
def t113034 : CertTree := (.conflictDup 1 3 8 10)
theorem t113034_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,9,4,7,5] [] [] t113034 = true := by
  decide +kernel
def t113033 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113033_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,9,4,7,5] [10] [] t113033 = true := by
  decide +kernel
def t113032 : CertTree := (.advance 7 9 t151389)
theorem t113032_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,10,4,7,5] [] [] t113032 = true := by
  dsimp only [t113032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151389_ok]
  decide +kernel
def t113031 : CertTree := (.conflictDup 1 3 8 10)
theorem t113031_ok : checkTreeNode 11 72 11 [1,2,10,6,9,8,0,4,7,5] [] [] t113031 = true := by
  decide +kernel
def t113030 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t113030_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,0,4,7,5] [10] [] t113030 = true := by
  decide +kernel
def t113029 : CertTree := (.advance 7 9 t151388)
theorem t113029_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,9,4,7,5] [] [] t113029 = true := by
  dsimp only [t113029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151388_ok]
  decide +kernel
def t113028 : CertTree := (.conflictDup 1 3 8 10)
theorem t113028_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,9,4,7,5] [] [] t113028 = true := by
  decide +kernel
def t113027 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113027_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,9,4,7,5] [10] [] t113027 = true := by
  decide +kernel
def t113026 : CertTree := (.conflictDup 3 5 6 8)
theorem t113026_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,10,4,7,5] [] [] t113026 = true := by
  decide +kernel
def t113025 : CertTree := (.conflictDup 1 3 8 10)
theorem t113025_ok : checkTreeNode 11 72 11 [1,2,10,6,8,9,0,4,7,5] [] [] t113025 = true := by
  decide +kernel
def t113024 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t113024_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,0,4,7,5] [10] [] t113024 = true := by
  decide +kernel
def t113023 : CertTree := (.conflictDup 4 6 6 9)
theorem t113023_ok : checkTreeNode 11 72 11 [1,2,0,6,10,9,7,4,8,5] [] [] t113023 = true := by
  decide +kernel
def t113022 : CertTree := (.conflictDup 0 3 8 10)
theorem t113022_ok : checkTreeNode 11 72 11 [1,2,10,6,0,9,7,4,8,5] [] [] t113022 = true := by
  decide +kernel
def t113021 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113021_ok : checkTreeNode 11 72 11 [1,2,0,6,0,9,7,4,8,5] [10] [] t113021 = true := by
  decide +kernel
def t113020 : CertTree := (.conflictDup 5 7 7 10)
theorem t113020_ok : checkTreeNode 11 72 11 [1,2,0,6,9,10,7,4,8,5] [] [] t113020 = true := by
  decide +kernel
def t113019 : CertTree := (.conflictDup 0 3 8 10)
theorem t113019_ok : checkTreeNode 11 72 11 [1,2,10,6,9,0,7,4,8,5] [] [] t113019 = true := by
  decide +kernel
def t113018 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113018_ok : checkTreeNode 11 72 11 [1,2,0,6,9,0,7,4,8,5] [10] [] t113018 = true := by
  decide +kernel
def t113017 : CertTree := (.conflictDup 4 6 7 10)
theorem t113017_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,7,4,9,5] [] [] t113017 = true := by
  decide +kernel
def t113016 : CertTree := (.conflictDup 1 4 7 10)
theorem t113016_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,7,4,9,5] [] [] t113016 = true := by
  decide +kernel
def t113015 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113015_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,7,4,9,5] [10] [] t113015 = true := by
  decide +kernel
def t113014 : CertTree := (.conflictDup 3 5 7 9)
theorem t113014_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,7,4,10,5] [] [] t113014 = true := by
  decide +kernel
def t113013 : CertTree := (.conflictDup 2 4 5 7)
theorem t113013_ok : checkTreeNode 11 72 11 [1,2,10,6,8,9,7,4,0,5] [] [] t113013 = true := by
  decide +kernel
def t113012 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113012_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,7,4,0,5] [10] [] t113012 = true := by
  decide +kernel
def t113011 : CertTree := (.conflictDup 5 7 7 10)
theorem t113011_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,10,4,8,5] [] [] t113011 = true := by
  decide +kernel
def t113010 : CertTree := (.conflictDup 0 3 8 10)
theorem t113010_ok : checkTreeNode 11 72 11 [1,2,10,6,9,7,0,4,8,5] [] [] t113010 = true := by
  decide +kernel
def t113009 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t113009_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,0,4,8,5] [10] [] t113009 = true := by
  decide +kernel
def t113008 : CertTree := (.branch false t151386 [(2,t151387)])
theorem t113008_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,8,4,9,5] [] [] t113008 = true := by
  dsimp only [t113008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151386_ok,t151387_ok]
  decide +kernel
def t113007 : CertTree := (.conflictDup 1 4 7 10)
theorem t113007_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,8,4,9,5] [] [] t113007 = true := by
  decide +kernel
def t113006 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113006_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,8,4,9,5] [10] [] t113006 = true := by
  decide +kernel
def t113005 : CertTree := (.conflictDup 4 6 8 10)
theorem t113005_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,9,4,10,5] [] [] t113005 = true := by
  decide +kernel
def t113004 : CertTree := (.conflictDup 0 3 6 8)
theorem t113004_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,9,4,0,5] [] [] t113004 = true := by
  decide +kernel
def t113003 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113003_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,9,4,0,5] [10] [] t113003 = true := by
  decide +kernel
def t113002 : CertTree := (.conflictDup 3 6 6 9)
theorem t113002_ok : checkTreeNode 11 72 11 [1,2,0,6,7,9,8,4,10,5] [] [] t113002 = true := by
  decide +kernel
def t113001 : CertTree := (.conflictDup 1 3 6 8)
theorem t113001_ok : checkTreeNode 11 72 11 [1,2,10,6,7,9,8,4,0,5] [] [] t113001 = true := by
  decide +kernel
def t113000 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113000_ok : checkTreeNode 11 72 11 [1,2,0,6,7,9,8,4,0,5] [10] [] t113000 = true := by
  decide +kernel
def t112999 : CertTree := (.branch false t151382 [(3,t151383),(4,t151384),(6,t151385)])
theorem t112999_ok : checkTreeNode 11 72 11 [1,2,6,0,0,7,0,4,10,5] [] [] t112999 = true := by
  dsimp only [t112999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151382_ok,t151383_ok,t151384_ok,t151385_ok]
  decide +kernel
def t112998 : CertTree := (.branch false t151378 [(3,t151379),(4,t151380),(8,t151381)])
theorem t112998_ok : checkTreeNode 11 72 11 [1,2,6,0,0,7,10,4,0,5] [] [] t112998 = true := by
  dsimp only [t112998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151378_ok,t151379_ok,t151380_ok,t151381_ok]
  decide +kernel
def t112997 : CertTree := (.branch false t151374 [(3,t151375),(6,t151376),(8,t151377)])
theorem t112997_ok : checkTreeNode 11 72 11 [1,2,6,0,10,7,0,4,0,5] [] [] t112997 = true := by
  dsimp only [t112997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151374_ok,t151375_ok,t151376_ok,t151377_ok]
  decide +kernel
def t112996 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t112996_ok : checkTreeNode 11 72 11 [1,2,6,10,0,7,0,4,0,5] [] [] t112996 = true := by
  decide +kernel
def t112995 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t112995_ok : checkTreeNode 11 72 11 [1,2,6,0,0,7,0,4,0,5] [10] [] t112995 = true := by
  decide +kernel
def t112994 : CertTree := (.branch false t151370 [(3,t151371),(5,t151372),(6,t151373)])
theorem t112994_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,0,4,10,5] [] [] t112994 = true := by
  dsimp only [t112994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151370_ok,t151371_ok,t151372_ok,t151373_ok]
  decide +kernel
def t112993 : CertTree := (.branch false t151366 [(3,t151367),(5,t151368),(8,t151369)])
theorem t112993_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,10,4,0,5] [] [] t112993 = true := by
  dsimp only [t112993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151366_ok,t151367_ok,t151368_ok,t151369_ok]
  decide +kernel
def t112992 : CertTree := (.branch false t151362 [(3,t151363),(6,t151364),(8,t151365)])
theorem t112992_ok : checkTreeNode 11 72 11 [1,2,6,0,7,10,0,4,0,5] [] [] t112992 = true := by
  dsimp only [t112992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151362_ok,t151363_ok,t151364_ok,t151365_ok]
  decide +kernel
def t112991 : CertTree := (.dual 5 [(1,p 0xa9494134463143188)] [])
theorem t112991_ok : checkTreeNode 11 72 11 [1,2,6,10,7,0,0,4,0,5] [] [] t112991 = true := by
  decide +kernel
def t112990 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t112990_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,0,4,0,5] [10] [] t112990 = true := by
  decide +kernel
def t112813 : CertTree := (.advance 7 9 t151302)
theorem t112813_ok : checkTreeNode 11 72 11 [1,2,0,9,5,10,8,4,7,6] [] [] t112813 = true := by
  dsimp only [t112813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151302_ok]
  decide +kernel
def t112812 : CertTree := (.conflictDup 0 3 8 10)
theorem t112812_ok : checkTreeNode 11 72 11 [1,2,10,9,5,0,8,4,7,6] [] [] t112812 = true := by
  decide +kernel
def t112811 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112811_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,8,4,7,6] [10] [] t112811 = true := by
  decide +kernel
def t112810 : CertTree := (.conflictDup 4 7 7 10)
theorem t112810_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,7,4,10,6] [] [] t112810 = true := by
  decide +kernel
def t112809 : CertTree := (.conflictDup 2 4 5 8)
theorem t112809_ok : checkTreeNode 11 72 11 [1,2,10,9,5,8,7,4,0,6] [] [] t112809 = true := by
  decide +kernel
def t112808 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112808_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,7,4,0,6] [10] [] t112808 = true := by
  decide +kernel
def t112807 : CertTree := (.conflictDup 5 7 8 10)
theorem t112807_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,7,4,10,6] [] [] t112807 = true := by
  decide +kernel
def t112806 : CertTree := (.conflictDup 1 4 5 8)
theorem t112806_ok : checkTreeNode 11 72 11 [1,2,10,8,5,9,7,4,0,6] [] [] t112806 = true := by
  decide +kernel
def t112805 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112805_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,7,4,0,6] [10] [] t112805 = true := by
  decide +kernel
def t112804 : CertTree := (.advance 0 3 t151301)
theorem t112804_ok : checkTreeNode 11 72 11 [1,2,8,0,5,7,9,4,0,6] [] [] t112804 = true := by
  dsimp only [t112804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151301_ok]
  decide +kernel
def t112803 : CertTree := (.branch false t151297 [(3,t151298),(5,t151299),(8,t151300)])
theorem t112803_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,8,4,0,6] [] [] t112803 = true := by
  dsimp only [t112803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151297_ok,t151298_ok,t151299_ok,t151300_ok]
  decide +kernel
def t112802 : CertTree := (.branch false t151293 [(3,t151294),(6,t151295),(8,t151296)])
theorem t112802_ok : checkTreeNode 11 72 11 [1,2,7,0,5,8,0,4,0,6] [] [] t112802 = true := by
  dsimp only [t112802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151293_ok,t151294_ok,t151295_ok,t151296_ok]
  decide +kernel
def t73891 : CertTree := (.branch false t113033 [(2,t113034),(4,t113035)])
theorem t73891_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,9,4,7,5] [] [] t73891 = true := by
  dsimp only [t73891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113033_ok,t113034_ok,t113035_ok]
  decide +kernel
def t73890 : CertTree := (.branch false t113030 [(2,t113031),(6,t113032)])
theorem t73890_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,0,4,7,5] [] [] t73890 = true := by
  dsimp only [t73890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113030_ok,t113031_ok,t113032_ok]
  decide +kernel
def t73889 : CertTree := (.conflictDup 0 3 8 10)
theorem t73889_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,0,4,7,5] [] [] t73889 = true := by
  decide +kernel
def t73888 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t73888_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,0,4,7,5] [9] [] t73888 = true := by
  decide +kernel
def t73887 : CertTree := (.branch false t113027 [(2,t113028),(5,t113029)])
theorem t73887_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,9,4,7,5] [] [] t73887 = true := by
  dsimp only [t73887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113027_ok,t113028_ok,t113029_ok]
  decide +kernel
def t73886 : CertTree := (.branch false t113024 [(2,t113025),(6,t113026)])
theorem t73886_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,0,4,7,5] [] [] t73886 = true := by
  dsimp only [t73886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113024_ok,t113025_ok,t113026_ok]
  decide +kernel
def t73885 : CertTree := (.conflictDup 0 3 8 10)
theorem t73885_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,0,4,7,5] [] [] t73885 = true := by
  decide +kernel
def t73884 : CertTree := (.dual 10000 [(455,p 0x154c6314318824418820c2),(227,p 0x13446314318824418820c2),(454,p 0x13446314318824418818c2),(1591,p 0x44d18c50e18c4),(228,p 0x3cd18c50e18c4),(227,p 0x318c)] [])
theorem t73884_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,0,4,7,5] [9] [] t73884 = true := by
  decide +kernel
def t73883 : CertTree := (.branch false t113021 [(2,t113022),(4,t113023)])
theorem t73883_ok : checkTreeNode 11 72 10 [1,2,0,6,0,9,7,4,8,5] [] [] t73883 = true := by
  dsimp only [t73883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113021_ok,t113022_ok,t113023_ok]
  decide +kernel
def t73882 : CertTree := (.branch false t113018 [(2,t113019),(5,t113020)])
theorem t73882_ok : checkTreeNode 11 72 10 [1,2,0,6,9,0,7,4,8,5] [] [] t73882 = true := by
  dsimp only [t73882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113018_ok,t113019_ok,t113020_ok]
  decide +kernel
def t73881 : CertTree := (.conflictDup 1 4 7 10)
theorem t73881_ok : checkTreeNode 11 72 10 [1,2,9,6,0,0,7,4,8,5] [] [] t73881 = true := by
  decide +kernel
def t73880 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73880_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,7,4,8,5] [9] [] t73880 = true := by
  decide +kernel
def t73879 : CertTree := (.branch false t113015 [(2,t113016),(4,t113017)])
theorem t73879_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,7,4,9,5] [] [] t73879 = true := by
  dsimp only [t73879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113015_ok,t113016_ok,t113017_ok]
  decide +kernel
def t73878 : CertTree := (.conflictDup 3 5 5 7)
theorem t73878_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,7,4,0,5] [] [] t73878 = true := by
  decide +kernel
def t73877 : CertTree := (.conflictDup 1 3 6 8)
theorem t73877_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,7,4,0,5] [] [] t73877 = true := by
  decide +kernel
def t73876 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73876_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,7,4,0,5] [9] [] t73876 = true := by
  decide +kernel
def t73875 : CertTree := (.conflictDup 3 5 8 10)
theorem t73875_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,7,4,9,5] [] [] t73875 = true := by
  decide +kernel
def t73874 : CertTree := (.branch false t113012 [(2,t113013),(8,t113014)])
theorem t73874_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,7,4,0,5] [] [] t73874 = true := by
  dsimp only [t73874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113012_ok,t113013_ok,t113014_ok]
  decide +kernel
def t73873 : CertTree := (.conflictDup 1 3 6 8)
theorem t73873_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,7,4,0,5] [] [] t73873 = true := by
  decide +kernel
def t73872 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73872_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,7,4,0,5] [9] [] t73872 = true := by
  decide +kernel
def t73871 : CertTree := (.conflictDup 6 8 8 10)
theorem t73871_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,9,4,8,5] [] [] t73871 = true := by
  decide +kernel
def t73870 : CertTree := (.branch false t113009 [(2,t113010),(6,t113011)])
theorem t73870_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,0,4,8,5] [] [] t73870 = true := by
  dsimp only [t73870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113009_ok,t113010_ok,t113011_ok]
  decide +kernel
def t73869 : CertTree := (.conflictDup 1 4 7 10)
theorem t73869_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,0,4,8,5] [] [] t73869 = true := by
  decide +kernel
def t73868 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t73868_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,0,4,8,5] [9] [] t73868 = true := by
  decide +kernel
def t73867 : CertTree := (.branch false t113006 [(2,t113007),(4,t113008)])
theorem t73867_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,8,4,9,5] [] [] t73867 = true := by
  dsimp only [t73867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113006_ok,t113007_ok,t113008_ok]
  decide +kernel
def t73866 : CertTree := (.conflictDup 3 5 5 7)
theorem t73866_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,8,4,0,5] [] [] t73866 = true := by
  decide +kernel
def t73865 : CertTree := (.conflictDup 0 3 6 8)
theorem t73865_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,8,4,0,5] [] [] t73865 = true := by
  decide +kernel
def t73864 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73864_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,8,4,0,5] [9] [] t73864 = true := by
  decide +kernel
def t73863 : CertTree := (.conflictDup 3 5 8 10)
theorem t73863_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,4,9,5] [] [] t73863 = true := by
  decide +kernel
def t73862 : CertTree := (.branch false t113003 [(2,t113004),(8,t113005)])
theorem t73862_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,9,4,0,5] [] [] t73862 = true := by
  dsimp only [t73862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113003_ok,t113004_ok,t113005_ok]
  decide +kernel
def t73861 : CertTree := (.conflictDup 2 4 4 6)
theorem t73861_ok : checkTreeNode 11 72 10 [1,2,9,6,8,7,0,4,0,5] [] [] t73861 = true := by
  decide +kernel
def t73860 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t73860_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,4,0,5] [9] [] t73860 = true := by
  decide +kernel
def t73859 : CertTree := (.conflictDup 3 5 7 9)
theorem t73859_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,8,4,9,5] [] [] t73859 = true := by
  decide +kernel
def t73858 : CertTree := (.branch false t113000 [(2,t113001),(8,t113002)])
theorem t73858_ok : checkTreeNode 11 72 10 [1,2,0,6,7,9,8,4,0,5] [] [] t73858 = true := by
  dsimp only [t73858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113000_ok,t113001_ok,t113002_ok]
  decide +kernel
def t73857 : CertTree := (.conflictDup 0 3 6 8)
theorem t73857_ok : checkTreeNode 11 72 10 [1,2,9,6,7,0,8,4,0,5] [] [] t73857 = true := by
  decide +kernel
def t73856 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73856_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,8,4,0,5] [9] [] t73856 = true := by
  decide +kernel
def t73855 : CertTree := (.conflictDup 3 5 7 9)
theorem t73855_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,4,9,5] [] [] t73855 = true := by
  decide +kernel
def t73854 : CertTree := (.conflictDup 3 5 6 8)
theorem t73854_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,9,4,0,5] [] [] t73854 = true := by
  decide +kernel
def t73853 : CertTree := (.conflictDup 2 4 4 6)
theorem t73853_ok : checkTreeNode 11 72 10 [1,2,9,6,7,8,0,4,0,5] [] [] t73853 = true := by
  decide +kernel
def t73852 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t73852_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,4,0,5] [9] [] t73852 = true := by
  decide +kernel
def t73851 : CertTree := (.branch false t112995 [(3,t112996),(4,t112997),(6,t112998),(8,t112999)])
theorem t73851_ok : checkTreeNode 11 72 10 [1,2,6,0,0,7,0,4,0,5] [] [] t73851 = true := by
  dsimp only [t73851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112995_ok,t112996_ok,t112997_ok,t112998_ok,t112999_ok]
  decide +kernel
def t73850 : CertTree := (.branch false t112990 [(3,t112991),(5,t112992),(6,t112993),(8,t112994)])
theorem t73850_ok : checkTreeNode 11 72 10 [1,2,6,0,7,0,0,4,0,5] [] [] t73850 = true := by
  dsimp only [t73850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112990_ok,t112991_ok,t112992_ok,t112993_ok,t112994_ok]
  decide +kernel
def t73718 : CertTree := (.conflictDup 5 7 7 10)
theorem t73718_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,8,4,7,6] [] [] t73718 = true := by
  decide +kernel
def t73717 : CertTree := (.branch false t112811 [(2,t112812),(5,t112813)])
theorem t73717_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,8,4,7,6] [] [] t73717 = true := by
  dsimp only [t73717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112811_ok,t112812_ok,t112813_ok]
  decide +kernel
def t73716 : CertTree := (.conflictDup 1 3 7 9)
theorem t73716_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,8,4,7,6] [] [] t73716 = true := by
  decide +kernel
def t73715 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73715_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,8,4,7,6] [9] [] t73715 = true := by
  decide +kernel
def t73714 : CertTree := (.conflictDup 4 6 8 10)
theorem t73714_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,7,4,8,6] [] [] t73714 = true := by
  decide +kernel
def t73713 : CertTree := (.conflictDup 3 5 8 10)
theorem t73713_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,7,4,8,6] [] [] t73713 = true := by
  decide +kernel
def t73712 : CertTree := (.conflictDup 0 3 7 9)
theorem t73712_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,7,4,8,6] [] [] t73712 = true := by
  decide +kernel
def t73711 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73711_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,7,4,8,6] [9] [] t73711 = true := by
  decide +kernel
def t73710 : CertTree := (.conflictDup 5 7 8 10)
theorem t73710_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,7,4,9,6] [] [] t73710 = true := by
  decide +kernel
def t73709 : CertTree := (.branch false t112808 [(2,t112809),(8,t112810)])
theorem t73709_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,7,4,0,6] [] [] t73709 = true := by
  dsimp only [t73709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112808_ok,t112809_ok,t112810_ok]
  decide +kernel
def t73708 : CertTree := (.conflictDup 1 3 6 8)
theorem t73708_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,7,4,0,6] [] [] t73708 = true := by
  decide +kernel
def t73707 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73707_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,7,4,0,6] [9] [] t73707 = true := by
  decide +kernel
def t73706 : CertTree := (.conflictDup 3 5 7 9)
theorem t73706_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,4,9,6] [] [] t73706 = true := by
  decide +kernel
def t73705 : CertTree := (.branch false t112805 [(2,t112806),(8,t112807)])
theorem t73705_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,7,4,0,6] [] [] t73705 = true := by
  dsimp only [t73705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112805_ok,t112806_ok,t112807_ok]
  decide +kernel
def t73704 : CertTree := (.conflictDup 1 3 6 8)
theorem t73704_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,7,4,0,6] [] [] t73704 = true := by
  decide +kernel
def t73703 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73703_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,4,0,6] [9] [] t73703 = true := by
  decide +kernel
def t73702 : CertTree := (.conflictDup 3 5 7 9)
theorem t73702_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,4,9,6] [] [] t73702 = true := by
  decide +kernel
def t73701 : CertTree := (.conflictDup 3 5 6 8)
theorem t73701_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,9,4,0,6] [] [] t73701 = true := by
  decide +kernel
def t73700 : CertTree := (.conflictDup 0 3 4 6)
theorem t73700_ok : checkTreeNode 11 72 10 [1,2,9,8,5,7,0,4,0,6] [] [] t73700 = true := by
  decide +kernel
def t73699 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73699_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,4,0,6] [9] [] t73699 = true := by
  decide +kernel
def t73698 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t73698_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,0,4,9,6] [] [] t73698 = true := by
  decide +kernel
def t73697 : CertTree := (.advance 1 3 t112804)
theorem t73697_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,9,4,0,6] [] [] t73697 = true := by
  dsimp only [t73697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112804_ok]
  decide +kernel
def t73696 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t73696_ok : checkTreeNode 11 72 10 [1,2,8,9,5,7,0,4,0,6] [] [] t73696 = true := by
  decide +kernel
def t73695 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t73695_ok : checkTreeNode 11 72 10 [1,2,8,0,5,7,0,4,0,6] [9] [] t73695 = true := by
  decide +kernel
def t73694 : CertTree := (.conflictDup 4 6 7 9)
theorem t73694_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,4,9,6] [] [] t73694 = true := by
  decide +kernel
def t73693 : CertTree := (.conflictDup 4 6 6 8)
theorem t73693_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,9,4,0,6] [] [] t73693 = true := by
  decide +kernel
def t73692 : CertTree := (.conflictDup 0 3 3 5)
theorem t73692_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,0,4,0,6] [] [] t73692 = true := by
  decide +kernel
def t73691 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73691_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,4,0,6] [9] [] t73691 = true := by
  decide +kernel
def t73690 : CertTree := (.advance 0 3 t112803)
theorem t73690_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,8,4,0,6] [] [] t73690 = true := by
  dsimp only [t73690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112803_ok]
  decide +kernel
def t73689 : CertTree := (.advance 0 3 t112802)
theorem t73689_ok : checkTreeNode 11 72 10 [1,2,7,0,5,8,0,4,0,6] [] [] t73689 = true := by
  dsimp only [t73689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112802_ok]
  decide +kernel
def t41403 : CertTree := (.conflictDup 6 8 8 10)
theorem t41403_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,8,4,7,5] [] [] t41403 = true := by
  decide +kernel
def t41402 : CertTree := (.branch false t73888 [(2,t73889),(4,t73890),(6,t73891)])
theorem t41402_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,0,4,7,5] [] [] t41402 = true := by
  dsimp only [t41402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73888_ok,t73889_ok,t73890_ok,t73891_ok]
  decide +kernel
def t41401 : CertTree := (.branch false t73884 [(2,t73885),(5,t73886),(6,t73887)])
theorem t41401_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,0,4,7,5] [] [] t41401 = true := by
  dsimp only [t41401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73884_ok,t73885_ok,t73886_ok,t73887_ok]
  decide +kernel
def t41400 : CertTree := (.conflictDup 1 4 7 10)
theorem t41400_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,0,4,7,5] [] [] t41400 = true := by
  decide +kernel
def t41399 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41399_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,0,4,7,5] [8] [] t41399 = true := by
  decide +kernel
def t41398 : CertTree := (.branch false t73880 [(2,t73881),(4,t73882),(5,t73883)])
theorem t41398_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,4,8,5] [] [] t41398 = true := by
  dsimp only [t41398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73880_ok,t73881_ok,t73882_ok,t73883_ok]
  decide +kernel
def t41397 : CertTree := (.branch false t73876 [(2,t73877),(4,t73878),(8,t73879)])
theorem t41397_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,7,4,0,5] [] [] t41397 = true := by
  dsimp only [t41397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73876_ok,t73877_ok,t73878_ok,t73879_ok]
  decide +kernel
def t41396 : CertTree := (.branch false t73872 [(2,t73873),(5,t73874),(8,t73875)])
theorem t41396_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,7,4,0,5] [] [] t41396 = true := by
  dsimp only [t41396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73872_ok,t73873_ok,t73874_ok,t73875_ok]
  decide +kernel
def t41395 : CertTree := (.conflictDup 0 3 6 8)
theorem t41395_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,7,4,0,5] [] [] t41395 = true := by
  decide +kernel
def t41394 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t41394_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,4,0,5] [8] [] t41394 = true := by
  decide +kernel
def t41393 : CertTree := (.branch false t73868 [(2,t73869),(4,t73870),(6,t73871)])
theorem t41393_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,4,8,5] [] [] t41393 = true := by
  dsimp only [t41393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73868_ok,t73869_ok,t73870_ok,t73871_ok]
  decide +kernel
def t41392 : CertTree := (.branch false t73864 [(2,t73865),(4,t73866),(8,t73867)])
theorem t41392_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,8,4,0,5] [] [] t41392 = true := by
  dsimp only [t41392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73864_ok,t73865_ok,t73866_ok,t73867_ok]
  decide +kernel
def t41391 : CertTree := (.branch false t73860 [(2,t73861),(6,t73862),(8,t73863)])
theorem t41391_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,0,4,0,5] [] [] t41391 = true := by
  dsimp only [t41391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73860_ok,t73861_ok,t73862_ok,t73863_ok]
  decide +kernel
def t41390 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41390_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,0,4,0,5] [] [] t41390 = true := by
  decide +kernel
def t41389 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t41389_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,4,0,5] [8] [] t41389 = true := by
  decide +kernel
def t41388 : CertTree := (.conflictDup 3 5 8 10)
theorem t41388_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,4,8,5] [] [] t41388 = true := by
  decide +kernel
def t41387 : CertTree := (.branch false t73856 [(2,t73857),(5,t73858),(8,t73859)])
theorem t41387_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,8,4,0,5] [] [] t41387 = true := by
  dsimp only [t41387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73856_ok,t73857_ok,t73858_ok,t73859_ok]
  decide +kernel
def t41386 : CertTree := (.branch false t73852 [(2,t73853),(6,t73854),(8,t73855)])
theorem t41386_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,0,4,0,5] [] [] t41386 = true := by
  dsimp only [t41386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73852_ok,t73853_ok,t73854_ok,t73855_ok]
  decide +kernel
def t41385 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t41385_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,0,4,0,5] [] [] t41385 = true := by
  decide +kernel
def t41384 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t41384_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,4,0,5] [8] [] t41384 = true := by
  decide +kernel
def t41383 : CertTree := (.advance 0 3 t73851)
theorem t41383_ok : checkTreeNode 11 72 9 [1,2,6,0,0,7,0,4,0,5] [] [] t41383 = true := by
  dsimp only [t41383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73851_ok]
  decide +kernel
def t41382 : CertTree := (.advance 0 3 t73850)
theorem t41382_ok : checkTreeNode 11 72 9 [1,2,6,0,7,0,0,4,0,5] [] [] t41382 = true := by
  dsimp only [t41382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73850_ok]
  decide +kernel
def t41205 : CertTree := (.branch false t73715 [(2,t73716),(3,t73717),(5,t73718)])
theorem t41205_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,8,4,7,6] [] [] t41205 = true := by
  dsimp only [t41205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73715_ok,t73716_ok,t73717_ok,t73718_ok]
  decide +kernel
def t41204 : CertTree := (.conflictDup 4 6 8 10)
theorem t41204_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,0,4,7,6] [] [] t41204 = true := by
  decide +kernel
def t41203 : CertTree := (.conflictDup 3 5 8 10)
theorem t41203_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,0,4,7,6] [] [] t41203 = true := by
  decide +kernel
def t41202 : CertTree := (.conflictDup 0 3 7 9)
theorem t41202_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,0,4,7,6] [] [] t41202 = true := by
  decide +kernel
def t41201 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41201_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,0,4,7,6] [8] [] t41201 = true := by
  decide +kernel
def t41200 : CertTree := (.branch false t73711 [(2,t73712),(3,t73713),(5,t73714)])
theorem t41200_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,4,8,6] [] [] t41200 = true := by
  dsimp only [t41200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73711_ok,t73712_ok,t73713_ok,t73714_ok]
  decide +kernel
def t41199 : CertTree := (.branch false t73707 [(2,t73708),(3,t73709),(8,t73710)])
theorem t41199_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,7,4,0,6] [] [] t41199 = true := by
  dsimp only [t41199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73707_ok,t73708_ok,t73709_ok,t73710_ok]
  decide +kernel
def t41198 : CertTree := (.branch false t73703 [(2,t73704),(5,t73705),(8,t73706)])
theorem t41198_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,7,4,0,6] [] [] t41198 = true := by
  dsimp only [t41198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73703_ok,t73704_ok,t73705_ok,t73706_ok]
  decide +kernel
def t41197 : CertTree := (.conflictDup 0 3 6 8)
theorem t41197_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,7,4,0,6] [] [] t41197 = true := by
  decide +kernel
def t41196 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41196_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,4,0,6] [8] [] t41196 = true := by
  decide +kernel
def t41195 : CertTree := (.conflictDup 4 6 7 9)
theorem t41195_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,4,8,6] [] [] t41195 = true := by
  decide +kernel
def t41194 : CertTree := (.conflictDup 4 6 6 8)
theorem t41194_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,8,4,0,6] [] [] t41194 = true := by
  decide +kernel
def t41193 : CertTree := (.branch false t73699 [(2,t73700),(6,t73701),(8,t73702)])
theorem t41193_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,0,4,0,6] [] [] t41193 = true := by
  dsimp only [t41193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73699_ok,t73700_ok,t73701_ok,t73702_ok]
  decide +kernel
def t41192 : CertTree := (.branch false t73695 [(3,t73696),(6,t73697),(8,t73698)])
theorem t41192_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,0,4,0,6] [] [] t41192 = true := by
  dsimp only [t41192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73695_ok,t73696_ok,t73697_ok,t73698_ok]
  decide +kernel
def t41191 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t41191_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,4,0,6] [8] [] t41191 = true := by
  decide +kernel
def t41190 : CertTree := (.conflictDup 3 5 7 9)
theorem t41190_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,4,8,6] [] [] t41190 = true := by
  decide +kernel
def t41189 : CertTree := (.conflictDup 3 5 6 8)
theorem t41189_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,8,4,0,6] [] [] t41189 = true := by
  decide +kernel
def t41188 : CertTree := (.branch false t73691 [(2,t73692),(6,t73693),(8,t73694)])
theorem t41188_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,0,4,0,6] [] [] t41188 = true := by
  dsimp only [t41188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73691_ok,t73692_ok,t73693_ok,t73694_ok]
  decide +kernel
def t41187 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t41187_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,0,4,0,6] [] [] t41187 = true := by
  decide +kernel
def t41186 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t41186_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,4,0,6] [8] [] t41186 = true := by
  decide +kernel
def t41185 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t41185_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,0,4,8,6] [] [] t41185 = true := by
  decide +kernel
def t41184 : CertTree := (.advance 1 3 t73690)
theorem t41184_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,8,4,0,6] [] [] t41184 = true := by
  dsimp only [t41184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73690_ok]
  decide +kernel
def t41183 : CertTree := (.advance 1 3 t73689)
theorem t41183_ok : checkTreeNode 11 72 9 [1,2,7,0,5,8,0,4,0,6] [] [] t41183 = true := by
  dsimp only [t41183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73689_ok]
  decide +kernel
def t41182 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t41182_ok : checkTreeNode 11 72 9 [1,2,7,8,5,0,0,4,0,6] [] [] t41182 = true := by
  decide +kernel
def t41181 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t41181_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,0,4,0,6] [8] [] t41181 = true := by
  decide +kernel
def t19841 : CertTree := (.branch false t41399 [(2,t41400),(4,t41401),(5,t41402),(6,t41403)])
theorem t19841_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,4,7,5] [] [] t19841 = true := by
  dsimp only [t19841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41399_ok,t41400_ok,t41401_ok,t41402_ok,t41403_ok]
  decide +kernel
def t19840 : CertTree := (.branch false t41394 [(2,t41395),(4,t41396),(5,t41397),(8,t41398)])
theorem t19840_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,7,4,0,5] [] [] t19840 = true := by
  dsimp only [t19840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41394_ok,t41395_ok,t41396_ok,t41397_ok,t41398_ok]
  decide +kernel
def t19839 : CertTree := (.branch false t41389 [(2,t41390),(4,t41391),(6,t41392),(8,t41393)])
theorem t19839_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,0,4,0,5] [] [] t19839 = true := by
  dsimp only [t19839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41389_ok,t41390_ok,t41391_ok,t41392_ok,t41393_ok]
  decide +kernel
def t19838 : CertTree := (.branch false t41384 [(2,t41385),(5,t41386),(6,t41387),(8,t41388)])
theorem t19838_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,0,4,0,5] [] [] t19838 = true := by
  dsimp only [t19838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41384_ok,t41385_ok,t41386_ok,t41387_ok,t41388_ok]
  decide +kernel
def t19837 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t19837_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,0,4,0,5] [] [] t19837 = true := by
  decide +kernel
def t19836 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t19836_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,4,0,5] [7] [] t19836 = true := by
  decide +kernel
def t19835 : CertTree := (.dual 8 [(1,p 0x2279a58a41842082102),(1,p 0x89e6922106),(2,p 0x79a294a)] [])
theorem t19835_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,0,4,7,5] [] [] t19835 = true := by
  decide +kernel
def t19834 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t19834_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,7,4,0,5] [] [] t19834 = true := by
  decide +kernel
def t19833 : CertTree := (.advance 1 3 t41383)
theorem t19833_ok : checkTreeNode 11 72 8 [1,2,6,0,0,7,0,4,0,5] [] [] t19833 = true := by
  dsimp only [t19833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41383_ok]
  decide +kernel
def t19832 : CertTree := (.advance 1 3 t41382)
theorem t19832_ok : checkTreeNode 11 72 8 [1,2,6,0,7,0,0,4,0,5] [] [] t19832 = true := by
  dsimp only [t19832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41382_ok]
  decide +kernel
def t19831 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t19831_ok : checkTreeNode 11 72 8 [1,2,6,7,0,0,0,4,0,5] [] [] t19831 = true := by
  decide +kernel
def t19830 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t19830_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,0,4,0,5] [7] [] t19830 = true := by
  decide +kernel
def t19757 : CertTree := (.branch false t41201 [(2,t41202),(3,t41203),(5,t41204),(6,t41205)])
theorem t19757_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,4,7,6] [] [] t19757 = true := by
  dsimp only [t19757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41201_ok,t41202_ok,t41203_ok,t41204_ok,t41205_ok]
  decide +kernel
def t19756 : CertTree := (.branch false t41196 [(2,t41197),(3,t41198),(5,t41199),(8,t41200)])
theorem t19756_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,7,4,0,6] [] [] t19756 = true := by
  dsimp only [t19756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41196_ok,t41197_ok,t41198_ok,t41199_ok,t41200_ok]
  decide +kernel
def t19755 : CertTree := (.branch false t41191 [(2,t41192),(3,t41193),(6,t41194),(8,t41195)])
theorem t19755_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,0,4,0,6] [] [] t19755 = true := by
  dsimp only [t19755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41191_ok,t41192_ok,t41193_ok,t41194_ok,t41195_ok]
  decide +kernel
def t19754 : CertTree := (.branch false t41186 [(2,t41187),(5,t41188),(6,t41189),(8,t41190)])
theorem t19754_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,0,4,0,6] [] [] t19754 = true := by
  dsimp only [t19754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41186_ok,t41187_ok,t41188_ok,t41189_ok,t41190_ok]
  decide +kernel
def t19753 : CertTree := (.branch false t41181 [(3,t41182),(5,t41183),(6,t41184),(8,t41185)])
theorem t19753_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,0,4,0,6] [] [] t19753 = true := by
  dsimp only [t19753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41181_ok,t41182_ok,t41183_ok,t41184_ok,t41185_ok]
  decide +kernel
def t19752 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t19752_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,4,0,6] [7] [] t19752 = true := by
  decide +kernel
def t7124 : CertTree := (.branch false t19836 [(2,t19837),(4,t19838),(5,t19839),(6,t19840),(8,t19841)])
theorem t7124_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,0,4,0,5] [] [] t7124 = true := by
  dsimp only [t7124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19836_ok,t19837_ok,t19838_ok,t19839_ok,t19840_ok,t19841_ok]
  decide +kernel
def t7123 : CertTree := (.branch false t19830 [(3,t19831),(4,t19832),(5,t19833),(6,t19834),(8,t19835)])
theorem t7123_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,0,4,0,5] [] [] t7123 = true := by
  dsimp only [t7123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19830_ok,t19831_ok,t19832_ok,t19833_ok,t19834_ok,t19835_ok]
  decide +kernel
def t7122 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t7122_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,4,0,5] [6] [] t7122 = true := by
  decide +kernel
def t7100 : CertTree := (.branch false t19752 [(2,t19753),(3,t19754),(5,t19755),(6,t19756),(8,t19757)])
theorem t7100_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,4,0,6] [] [] t7100 = true := by
  dsimp only [t7100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19752_ok,t19753_ok,t19754_ok,t19755_ok,t19756_ok,t19757_ok]
  decide +kernel
end Pure11L72
