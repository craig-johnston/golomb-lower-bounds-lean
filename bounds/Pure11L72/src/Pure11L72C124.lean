import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210190 : CertTree := (.conflictDup 5 7 8 10)
theorem t210190_ok : checkTreeNode 11 72 14 [1,4,7,0,3,13,2,8,9,6] [] [] t210190 = true := by
  decide +kernel
def t210189 : CertTree := (.conflictDup 2 5 7 10)
theorem t210189_ok : checkTreeNode 11 72 14 [1,4,7,13,3,0,2,8,9,6] [] [] t210189 = true := by
  decide +kernel
def t210188 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t210188_ok : checkTreeNode 11 72 14 [1,4,7,0,3,0,2,8,9,6] [13] [] t210188 = true := by
  decide +kernel
def t188238 : CertTree := (.conflictDup 4 6 8 10)
theorem t188238_ok : checkTreeNode 11 72 13 [1,5,4,0,3,12,2,11,8,7] [] [] t188238 = true := by
  decide +kernel
def t188237 : CertTree := (.conflictDup 3 5 8 10)
theorem t188237_ok : checkTreeNode 11 72 13 [1,5,4,12,3,0,2,11,8,7] [] [] t188237 = true := by
  decide +kernel
def t188236 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188236_ok : checkTreeNode 11 72 13 [1,5,4,0,3,0,2,11,8,7] [12] [] t188236 = true := by
  decide +kernel
def t188235 : CertTree := (.conflictDup 5 7 8 10)
theorem t188235_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,2,9,8,6] [] [] t188235 = true := by
  decide +kernel
def t188234 : CertTree := (.conflictDup 1 4 7 10)
theorem t188234_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,2,9,8,6] [] [] t188234 = true := by
  decide +kernel
def t188233 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188233_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,2,9,8,6] [12] [] t188233 = true := by
  decide +kernel
def t188232 : CertTree := (.branch false t210188 [(3,t210189),(5,t210190)])
theorem t188232_ok : checkTreeNode 11 72 13 [1,4,7,0,3,0,2,8,9,6] [] [] t188232 = true := by
  dsimp only [t188232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210188_ok,t210189_ok,t210190_ok]
  decide +kernel
def t157693 : CertTree := (.branch false t188236 [(3,t188237),(5,t188238)])
theorem t157693_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,2,11,8,7] [] [] t157693 = true := by
  dsimp only [t157693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188236_ok,t188237_ok,t188238_ok]
  decide +kernel
def t157692 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t157692_ok : checkTreeNode 11 72 12 [1,5,4,0,3,11,2,0,8,7] [] [] t157692 = true := by
  decide +kernel
def t157691 : CertTree := (.conflictDup 2 4 8 10)
theorem t157691_ok : checkTreeNode 11 72 12 [1,5,4,11,3,0,2,0,8,7] [] [] t157691 = true := by
  decide +kernel
def t157690 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157690_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,2,0,8,7] [11] [] t157690 = true := by
  decide +kernel
def t157689 : CertTree := (.dual 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] [])
theorem t157689_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,2,11,7,8] [] [] t157689 = true := by
  decide +kernel
def t157688 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t157688_ok : checkTreeNode 11 72 12 [1,5,4,0,3,11,2,0,7,8] [] [] t157688 = true := by
  decide +kernel
def t157687 : CertTree := (.conflictDup 2 4 8 10)
theorem t157687_ok : checkTreeNode 11 72 12 [1,5,4,11,3,0,2,0,7,8] [] [] t157687 = true := by
  decide +kernel
def t157686 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157686_ok : checkTreeNode 11 72 12 [1,5,4,0,3,0,2,0,7,8] [11] [] t157686 = true := by
  decide +kernel
def t157685 : CertTree := (.conflictDup 5 7 8 10)
theorem t157685_ok : checkTreeNode 11 72 12 [1,4,0,9,3,11,2,8,7,6] [] [] t157685 = true := by
  decide +kernel
def t157684 : CertTree := (.conflictDup 1 3 7 9)
theorem t157684_ok : checkTreeNode 11 72 12 [1,4,11,9,3,0,2,8,7,6] [] [] t157684 = true := by
  decide +kernel
def t157683 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157683_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,2,8,7,6] [11] [] t157683 = true := by
  decide +kernel
def t157682 : CertTree := (.conflictDup 4 6 8 10)
theorem t157682_ok : checkTreeNode 11 72 12 [1,4,0,10,3,11,2,7,8,6] [] [] t157682 = true := by
  decide +kernel
def t157681 : CertTree := (.conflictDup 2 4 7 10)
theorem t157681_ok : checkTreeNode 11 72 12 [1,4,11,10,3,0,2,7,8,6] [] [] t157681 = true := by
  decide +kernel
def t157680 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157680_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,2,7,8,6] [11] [] t157680 = true := by
  decide +kernel
def t157679 : CertTree := (.conflictDup 4 7 8 10)
theorem t157679_ok : checkTreeNode 11 72 12 [1,4,8,0,3,11,2,7,10,6] [] [] t157679 = true := by
  decide +kernel
def t157678 : CertTree := (.conflictDup 1 4 7 10)
theorem t157678_ok : checkTreeNode 11 72 12 [1,4,8,11,3,0,2,7,10,6] [] [] t157678 = true := by
  decide +kernel
def t157677 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t157677_ok : checkTreeNode 11 72 12 [1,4,8,0,3,0,2,7,10,6] [11] [] t157677 = true := by
  decide +kernel
def t157676 : CertTree := (.branch false t188233 [(2,t188234),(5,t188235)])
theorem t157676_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,2,9,8,6] [] [] t157676 = true := by
  dsimp only [t157676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188233_ok,t188234_ok,t188235_ok]
  decide +kernel
def t157675 : CertTree := (.advance 0 3 t188232)
theorem t157675_ok : checkTreeNode 11 72 12 [1,4,7,0,3,0,2,8,9,6] [] [] t157675 = true := by
  dsimp only [t157675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188232_ok]
  decide +kernel
def t157674 : CertTree := (.conflictDup 5 7 8 10)
theorem t157674_ok : checkTreeNode 11 72 12 [1,4,0,9,3,11,2,8,6,7] [] [] t157674 = true := by
  decide +kernel
def t157673 : CertTree := (.conflictDup 2 5 6 10)
theorem t157673_ok : checkTreeNode 11 72 12 [1,4,11,9,3,0,2,8,6,7] [] [] t157673 = true := by
  decide +kernel
def t157672 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157672_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,2,8,6,7] [11] [] t157672 = true := by
  decide +kernel
def t157671 : CertTree := (.conflictDup 4 7 7 9)
theorem t157671_ok : checkTreeNode 11 72 12 [1,4,9,0,3,11,2,6,10,7] [] [] t157671 = true := by
  decide +kernel
def t157670 : CertTree := (.conflictDup 2 5 7 10)
theorem t157670_ok : checkTreeNode 11 72 12 [1,4,9,11,3,0,2,6,10,7] [] [] t157670 = true := by
  decide +kernel
def t157669 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t157669_ok : checkTreeNode 11 72 12 [1,4,9,0,3,0,2,6,10,7] [11] [] t157669 = true := by
  decide +kernel
def t120682 : CertTree := (.branch false t157690 [(3,t157691),(5,t157692),(7,t157693)])
theorem t120682_ok : checkTreeNode 11 72 11 [1,5,4,0,3,0,2,0,8,7] [] [] t120682 = true := by
  dsimp only [t120682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157690_ok,t157691_ok,t157692_ok,t157693_ok]
  decide +kernel
def t120681 : CertTree := (.branch false t157686 [(3,t157687),(5,t157688),(7,t157689)])
theorem t120681_ok : checkTreeNode 11 72 11 [1,5,4,0,3,0,2,0,7,8] [] [] t120681 = true := by
  dsimp only [t120681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157686_ok,t157687_ok,t157688_ok,t157689_ok]
  decide +kernel
def t120680 : CertTree := (.branch false t157683 [(2,t157684),(5,t157685)])
theorem t120680_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,2,8,7,6] [] [] t120680 = true := by
  dsimp only [t120680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157683_ok,t157684_ok,t157685_ok]
  decide +kernel
def t120679 : CertTree := (.conflictDup 4 7 7 9)
theorem t120679_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,2,7,8,6] [] [] t120679 = true := by
  decide +kernel
def t120678 : CertTree := (.branch false t157680 [(2,t157681),(5,t157682)])
theorem t120678_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,2,7,8,6] [] [] t120678 = true := by
  dsimp only [t120678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157680_ok,t157681_ok,t157682_ok]
  decide +kernel
def t120677 : CertTree := (.conflictDup 1 3 8 10)
theorem t120677_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,2,7,8,6] [] [] t120677 = true := by
  decide +kernel
def t120676 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120676_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,2,7,8,6] [10] [] t120676 = true := by
  decide +kernel
def t120675 : CertTree := (.branch false t157677 [(3,t157678),(5,t157679)])
theorem t120675_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,2,7,10,6] [] [] t120675 = true := by
  dsimp only [t120675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157677_ok,t157678_ok,t157679_ok]
  decide +kernel
def t120674 : CertTree := (.conflictDup 1 3 5 7)
theorem t120674_ok : checkTreeNode 11 72 11 [1,4,8,0,3,10,2,7,0,6] [] [] t120674 = true := by
  decide +kernel
def t120673 : CertTree := (.conflictDup 0 3 3 5)
theorem t120673_ok : checkTreeNode 11 72 11 [1,4,8,10,3,0,2,7,0,6] [] [] t120673 = true := by
  decide +kernel
def t120672 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120672_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,2,7,0,6] [10] [] t120672 = true := by
  decide +kernel
def t120671 : CertTree := (.advance 6 8 t157676)
theorem t120671_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,2,9,8,6] [] [] t120671 = true := by
  dsimp only [t120671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157676_ok]
  decide +kernel
def t120670 : CertTree := (.advance 1 3 t157675)
theorem t120670_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,2,8,9,6] [] [] t120670 = true := by
  dsimp only [t120670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157675_ok]
  decide +kernel
def t120669 : CertTree := (.branch false t157672 [(2,t157673),(5,t157674)])
theorem t120669_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,2,8,6,7] [] [] t120669 = true := by
  dsimp only [t120669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157672_ok,t157673_ok,t157674_ok]
  decide +kernel
def t120668 : CertTree := (.conflictDup 4 6 7 9)
theorem t120668_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,2,7,6,8] [] [] t120668 = true := by
  decide +kernel
def t120667 : CertTree := (.conflictDup 3 5 7 9)
theorem t120667_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,2,7,6,8] [] [] t120667 = true := by
  decide +kernel
def t120666 : CertTree := (.conflictDup 1 3 8 10)
theorem t120666_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,2,7,6,8] [] [] t120666 = true := by
  decide +kernel
def t120665 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120665_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,2,7,6,8] [10] [] t120665 = true := by
  decide +kernel
def t120664 : CertTree := (.conflictDup 4 7 7 9)
theorem t120664_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,2,6,9,7] [] [] t120664 = true := by
  decide +kernel
def t120663 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t120663_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,2,6,9,7] [] [] t120663 = true := by
  decide +kernel
def t120662 : CertTree := (.conflictDup 0 3 7 9)
theorem t120662_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,2,6,9,7] [] [] t120662 = true := by
  decide +kernel
def t120661 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120661_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,2,6,9,7] [10] [] t120661 = true := by
  decide +kernel
def t120660 : CertTree := (.branch false t157669 [(3,t157670),(5,t157671)])
theorem t120660_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,2,6,10,7] [] [] t120660 = true := by
  dsimp only [t120660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157669_ok,t157670_ok,t157671_ok]
  decide +kernel
def t120659 : CertTree := (.conflictDup 1 3 4 6)
theorem t120659_ok : checkTreeNode 11 72 11 [1,4,9,0,3,10,2,6,0,7] [] [] t120659 = true := by
  decide +kernel
def t120658 : CertTree := (.conflictDup 1 3 3 5)
theorem t120658_ok : checkTreeNode 11 72 11 [1,4,9,10,3,0,2,6,0,7] [] [] t120658 = true := by
  decide +kernel
def t120657 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120657_ok : checkTreeNode 11 72 11 [1,4,9,0,3,0,2,6,0,7] [10] [] t120657 = true := by
  decide +kernel
def t82152 : CertTree := (.conflictDup 0 3 6 8)
theorem t82152_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,2,9,8,5] [] [] t82152 = true := by
  decide +kernel
def t82151 : CertTree := (.conflictDup 0 3 5 7)
theorem t82151_ok : checkTreeNode 11 72 10 [1,6,4,0,3,9,2,0,8,5] [] [] t82151 = true := by
  decide +kernel
def t82150 : CertTree := (.conflictDup 2 4 8 10)
theorem t82150_ok : checkTreeNode 11 72 10 [1,6,4,9,3,0,2,0,8,5] [] [] t82150 = true := by
  decide +kernel
def t82149 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82149_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,2,0,8,5] [9] [] t82149 = true := by
  decide +kernel
def t82148 : CertTree := (.conflictDup 0 3 6 8)
theorem t82148_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,2,9,5,8] [] [] t82148 = true := by
  decide +kernel
def t82147 : CertTree := (.conflictDup 0 3 5 7)
theorem t82147_ok : checkTreeNode 11 72 10 [1,6,4,0,3,9,2,0,5,8] [] [] t82147 = true := by
  decide +kernel
def t82146 : CertTree := (.conflictDup 2 4 8 10)
theorem t82146_ok : checkTreeNode 11 72 10 [1,6,4,9,3,0,2,0,5,8] [] [] t82146 = true := by
  decide +kernel
def t82145 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82145_ok : checkTreeNode 11 72 10 [1,6,4,0,3,0,2,0,5,8] [9] [] t82145 = true := by
  decide +kernel
def t82144 : CertTree := (.advance 0 3 t120682)
theorem t82144_ok : checkTreeNode 11 72 10 [1,5,4,0,3,0,2,0,8,7] [] [] t82144 = true := by
  dsimp only [t82144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120682_ok]
  decide +kernel
def t82143 : CertTree := (.advance 0 3 t120681)
theorem t82143_ok : checkTreeNode 11 72 10 [1,5,4,0,3,0,2,0,7,8] [] [] t82143 = true := by
  dsimp only [t82143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120681_ok]
  decide +kernel
def t82142 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t82142_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,2,8,7,6] [] [] t82142 = true := by
  decide +kernel
def t82141 : CertTree := (.advance 6 8 t120680)
theorem t82141_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,2,8,7,6] [] [] t82141 = true := by
  dsimp only [t82141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120680_ok]
  decide +kernel
def t82140 : CertTree := (.conflictDup 1 3 8 10)
theorem t82140_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,2,8,7,6] [] [] t82140 = true := by
  decide +kernel
def t82139 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82139_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,2,8,7,6] [9] [] t82139 = true := by
  decide +kernel
def t82138 : CertTree := (.conflictDup 3 5 6 8)
theorem t82138_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,2,9,7,6] [] [] t82138 = true := by
  decide +kernel
def t82137 : CertTree := (.conflictDup 3 5 5 7)
theorem t82137_ok : checkTreeNode 11 72 10 [1,4,0,8,3,9,2,0,7,6] [] [] t82137 = true := by
  decide +kernel
def t82136 : CertTree := (.conflictDup 1 3 8 10)
theorem t82136_ok : checkTreeNode 11 72 10 [1,4,9,8,3,0,2,0,7,6] [] [] t82136 = true := by
  decide +kernel
def t82135 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t82135_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,2,0,7,6] [9] [] t82135 = true := by
  decide +kernel
def t82134 : CertTree := (.branch false t120676 [(2,t120677),(3,t120678),(5,t120679)])
theorem t82134_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,2,7,8,6] [] [] t82134 = true := by
  dsimp only [t82134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120676_ok,t120677_ok,t120678_ok,t120679_ok]
  decide +kernel
def t82133 : CertTree := (.branch false t120672 [(3,t120673),(5,t120674),(8,t120675)])
theorem t82133_ok : checkTreeNode 11 72 10 [1,4,8,0,3,0,2,7,0,6] [] [] t82133 = true := by
  dsimp only [t82133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120672_ok,t120673_ok,t120674_ok,t120675_ok]
  decide +kernel
def t82132 : CertTree := (.advance 3 5 t120671)
theorem t82132_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,2,9,8,6] [] [] t82132 = true := by
  dsimp only [t82132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120671_ok]
  decide +kernel
def t82131 : CertTree := (.conflictDup 4 7 8 10)
theorem t82131_ok : checkTreeNode 11 72 10 [1,4,0,7,3,9,2,0,8,6] [] [] t82131 = true := by
  decide +kernel
def t82130 : CertTree := (.conflictDup 0 3 8 10)
theorem t82130_ok : checkTreeNode 11 72 10 [1,4,9,7,3,0,2,0,8,6] [] [] t82130 = true := by
  decide +kernel
def t82129 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82129_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,2,0,8,6] [9] [] t82129 = true := by
  decide +kernel
def t82128 : CertTree := (.conflictDup 1 3 6 8)
theorem t82128_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,2,9,8,6] [] [] t82128 = true := by
  decide +kernel
def t82127 : CertTree := (.conflictDup 4 7 8 10)
theorem t82127_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,2,0,8,6] [] [] t82127 = true := by
  decide +kernel
def t82126 : CertTree := (.conflictDup 0 3 3 5)
theorem t82126_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,2,0,8,6] [] [] t82126 = true := by
  decide +kernel
def t82125 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82125_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,2,0,8,6] [9] [] t82125 = true := by
  decide +kernel
def t82124 : CertTree := (.advance 6 8 t120670)
theorem t82124_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,2,8,9,6] [] [] t82124 = true := by
  dsimp only [t82124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120670_ok]
  decide +kernel
def t82123 : CertTree := (.conflictDup 1 3 5 7)
theorem t82123_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,2,8,0,6] [] [] t82123 = true := by
  decide +kernel
def t82122 : CertTree := (.conflictDup 0 3 3 5)
theorem t82122_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,2,8,0,6] [] [] t82122 = true := by
  decide +kernel
def t82121 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t82121_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,2,8,0,6] [9] [] t82121 = true := by
  decide +kernel
def t82120 : CertTree := (.conflictDup 4 7 7 9)
theorem t82120_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,2,8,6,7] [] [] t82120 = true := by
  decide +kernel
def t82119 : CertTree := (.advance 6 8 t120669)
theorem t82119_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,2,8,6,7] [] [] t82119 = true := by
  dsimp only [t82119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120669_ok]
  decide +kernel
def t82118 : CertTree := (.conflictDup 1 3 8 10)
theorem t82118_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,2,8,6,7] [] [] t82118 = true := by
  decide +kernel
def t82117 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82117_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,2,8,6,7] [9] [] t82117 = true := by
  decide +kernel
def t82116 : CertTree := (.conflictDup 3 5 6 8)
theorem t82116_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,2,9,6,7] [] [] t82116 = true := by
  decide +kernel
def t82115 : CertTree := (.conflictDup 3 5 5 7)
theorem t82115_ok : checkTreeNode 11 72 10 [1,4,0,8,3,9,2,0,6,7] [] [] t82115 = true := by
  decide +kernel
def t82114 : CertTree := (.conflictDup 1 3 8 10)
theorem t82114_ok : checkTreeNode 11 72 10 [1,4,9,8,3,0,2,0,6,7] [] [] t82114 = true := by
  decide +kernel
def t82113 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82113_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,2,0,6,7] [9] [] t82113 = true := by
  decide +kernel
def t82112 : CertTree := (.branch false t120665 [(2,t120666),(3,t120667),(5,t120668)])
theorem t82112_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,2,7,6,8] [] [] t82112 = true := by
  dsimp only [t82112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120665_ok,t120666_ok,t120667_ok,t120668_ok]
  decide +kernel
def t82111 : CertTree := (.conflictDup 1 3 6 8)
theorem t82111_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,2,9,6,8] [] [] t82111 = true := by
  decide +kernel
def t82110 : CertTree := (.conflictDup 4 7 8 10)
theorem t82110_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,2,0,6,8] [] [] t82110 = true := by
  decide +kernel
def t82109 : CertTree := (.conflictDup 0 3 3 5)
theorem t82109_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,2,0,6,8] [] [] t82109 = true := by
  decide +kernel
def t82108 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82108_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,2,0,6,8] [9] [] t82108 = true := by
  decide +kernel
def t82107 : CertTree := (.branch false t120661 [(2,t120662),(3,t120663),(5,t120664)])
theorem t82107_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,2,6,9,7] [] [] t82107 = true := by
  dsimp only [t82107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120661_ok,t120662_ok,t120663_ok,t120664_ok]
  decide +kernel
def t82106 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t82106_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,2,6,0,7] [] [] t82106 = true := by
  decide +kernel
def t82105 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t82105_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,2,6,0,7] [] [] t82105 = true := by
  decide +kernel
def t82104 : CertTree := (.branch false t120657 [(3,t120658),(5,t120659),(8,t120660)])
theorem t82104_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,2,6,0,7] [] [] t82104 = true := by
  dsimp only [t82104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120657_ok,t120658_ok,t120659_ok,t120660_ok]
  decide +kernel
def t82103 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t82103_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,2,6,0,7] [9] [] t82103 = true := by
  decide +kernel
def t82102 : CertTree := (.conflictDup 0 3 6 8)
theorem t82102_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,2,9,8,7] [] [] t82102 = true := by
  decide +kernel
def t82101 : CertTree := (.conflictDup 0 3 5 7)
theorem t82101_ok : checkTreeNode 11 72 10 [1,4,6,0,3,9,2,0,8,7] [] [] t82101 = true := by
  decide +kernel
def t82100 : CertTree := (.conflictDup 2 4 8 10)
theorem t82100_ok : checkTreeNode 11 72 10 [1,4,6,9,3,0,2,0,8,7] [] [] t82100 = true := by
  decide +kernel
def t82099 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82099_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,2,0,8,7] [9] [] t82099 = true := by
  decide +kernel
def t82098 : CertTree := (.conflictDup 0 3 6 8)
theorem t82098_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,2,9,7,8] [] [] t82098 = true := by
  decide +kernel
def t82097 : CertTree := (.conflictDup 0 3 5 7)
theorem t82097_ok : checkTreeNode 11 72 10 [1,4,6,0,3,9,2,0,7,8] [] [] t82097 = true := by
  decide +kernel
def t82096 : CertTree := (.conflictDup 2 4 8 10)
theorem t82096_ok : checkTreeNode 11 72 10 [1,4,6,9,3,0,2,0,7,8] [] [] t82096 = true := by
  decide +kernel
def t82095 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82095_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,2,0,7,8] [9] [] t82095 = true := by
  decide +kernel
def t48288 : CertTree := (.conflictDup 4 6 6 8)
theorem t48288_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,2,8,6,5] [] [] t48288 = true := by
  decide +kernel
def t48287 : CertTree := (.conflictDup 3 5 8 10)
theorem t48287_ok : checkTreeNode 11 72 9 [1,0,4,8,3,7,2,0,6,5] [] [] t48287 = true := by
  decide +kernel
def t48286 : CertTree := (.conflictDup 0 2 5 7)
theorem t48286_ok : checkTreeNode 11 72 9 [1,8,4,0,3,7,2,0,6,5] [] [] t48286 = true := by
  decide +kernel
def t48285 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t48285_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,2,0,6,5] [8] [] t48285 = true := by
  decide +kernel
def t48284 : CertTree := (.branch false t82149 [(3,t82150),(5,t82151),(7,t82152)])
theorem t48284_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,2,0,8,5] [] [] t48284 = true := by
  dsimp only [t48284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82149_ok,t82150_ok,t82151_ok,t82152_ok]
  decide +kernel
def t48283 : CertTree := (.conflictDup 1 3 6 8)
theorem t48283_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,2,8,0,5] [] [] t48283 = true := by
  decide +kernel
def t48282 : CertTree := (.conflictDup 1 3 5 7)
theorem t48282_ok : checkTreeNode 11 72 9 [1,6,4,0,3,8,2,0,0,5] [] [] t48282 = true := by
  decide +kernel
def t48281 : CertTree := (.conflictDup 0 3 3 5)
theorem t48281_ok : checkTreeNode 11 72 9 [1,6,4,8,3,0,2,0,0,5] [] [] t48281 = true := by
  decide +kernel
def t48280 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t48280_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,2,0,0,5] [8] [] t48280 = true := by
  decide +kernel
def t48279 : CertTree := (.branch false t82145 [(3,t82146),(5,t82147),(7,t82148)])
theorem t48279_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,2,0,5,8] [] [] t48279 = true := by
  dsimp only [t48279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82145_ok,t82146_ok,t82147_ok,t82148_ok]
  decide +kernel
def t48278 : CertTree := (.conflictDup 1 3 6 8)
theorem t48278_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,2,8,5,0] [] [] t48278 = true := by
  decide +kernel
def t48277 : CertTree := (.conflictDup 1 3 5 7)
theorem t48277_ok : checkTreeNode 11 72 9 [1,6,4,0,3,8,2,0,5,0] [] [] t48277 = true := by
  decide +kernel
def t48276 : CertTree := (.conflictDup 0 3 3 5)
theorem t48276_ok : checkTreeNode 11 72 9 [1,6,4,8,3,0,2,0,5,0] [] [] t48276 = true := by
  decide +kernel
def t48275 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48275_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,2,0,5,0] [8] [] t48275 = true := by
  decide +kernel
def t48274 : CertTree := (.advance 1 3 t82144)
theorem t48274_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,2,0,8,7] [] [] t48274 = true := by
  dsimp only [t48274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82144_ok]
  decide +kernel
def t48273 : CertTree := (.conflictDup 0 3 6 8)
theorem t48273_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,2,8,0,7] [] [] t48273 = true := by
  decide +kernel
def t48272 : CertTree := (.conflictDup 0 3 5 7)
theorem t48272_ok : checkTreeNode 11 72 9 [1,5,4,0,3,8,2,0,0,7] [] [] t48272 = true := by
  decide +kernel
def t48271 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t48271_ok : checkTreeNode 11 72 9 [1,5,4,8,3,0,2,0,0,7] [] [] t48271 = true := by
  decide +kernel
def t48270 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t48270_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,2,0,0,7] [8] [] t48270 = true := by
  decide +kernel
def t48269 : CertTree := (.advance 1 3 t82143)
theorem t48269_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,2,0,7,8] [] [] t48269 = true := by
  dsimp only [t48269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82143_ok]
  decide +kernel
def t48268 : CertTree := (.conflictDup 0 3 6 8)
theorem t48268_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,2,8,7,0] [] [] t48268 = true := by
  decide +kernel
def t48267 : CertTree := (.conflictDup 0 3 5 7)
theorem t48267_ok : checkTreeNode 11 72 9 [1,5,4,0,3,8,2,0,7,0] [] [] t48267 = true := by
  decide +kernel
def t48266 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48266_ok : checkTreeNode 11 72 9 [1,5,4,8,3,0,2,0,7,0] [] [] t48266 = true := by
  decide +kernel
def t48265 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48265_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,2,0,7,0] [8] [] t48265 = true := by
  decide +kernel
def t48264 : CertTree := (.branch false t82139 [(2,t82140),(3,t82141),(5,t82142)])
theorem t48264_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,8,7,6] [] [] t48264 = true := by
  dsimp only [t48264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82139_ok,t82140_ok,t82141_ok,t82142_ok]
  decide +kernel
def t48263 : CertTree := (.conflictDup 4 7 8 10)
theorem t48263_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,2,0,7,6] [] [] t48263 = true := by
  decide +kernel
def t48262 : CertTree := (.branch false t82135 [(2,t82136),(5,t82137),(7,t82138)])
theorem t48262_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,2,0,7,6] [] [] t48262 = true := by
  dsimp only [t48262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82135_ok,t82136_ok,t82137_ok,t82138_ok]
  decide +kernel
def t48261 : CertTree := (.conflictDup 0 3 8 10)
theorem t48261_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,2,0,7,6] [] [] t48261 = true := by
  decide +kernel
def t48260 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t48260_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,0,7,6] [8] [] t48260 = true := by
  decide +kernel
def t48259 : CertTree := (.advance 6 8 t82134)
theorem t48259_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,7,8,6] [] [] t48259 = true := by
  dsimp only [t48259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82134_ok]
  decide +kernel
def t48258 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t48258_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,2,7,0,6] [] [] t48258 = true := by
  decide +kernel
def t48257 : CertTree := (.dual 10000 [(556,p 0x54a4a0524e4c831441882c518828c2),(555,p 0x54a4a0524e44831439882c518828c2),(2778,p 0x4a52)] [])
theorem t48257_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,2,7,0,6] [] [] t48257 = true := by
  decide +kernel
def t48256 : CertTree := (.advance 6 8 t82133)
theorem t48256_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,2,7,0,6] [] [] t48256 = true := by
  dsimp only [t48256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82133_ok]
  decide +kernel
def t48255 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t48255_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,7,0,6] [8] [] t48255 = true := by
  decide +kernel
def t48254 : CertTree := (.branch false t82129 [(2,t82130),(5,t82131),(7,t82132)])
theorem t48254_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,2,0,8,6] [] [] t48254 = true := by
  dsimp only [t48254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82129_ok,t82130_ok,t82131_ok,t82132_ok]
  decide +kernel
def t48253 : CertTree := (.conflictDup 3 5 6 8)
theorem t48253_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,2,8,0,6] [] [] t48253 = true := by
  decide +kernel
def t48252 : CertTree := (.conflictDup 3 5 5 7)
theorem t48252_ok : checkTreeNode 11 72 9 [1,4,0,7,3,8,2,0,0,6] [] [] t48252 = true := by
  decide +kernel
def t48251 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48251_ok : checkTreeNode 11 72 9 [1,4,8,7,3,0,2,0,0,6] [] [] t48251 = true := by
  decide +kernel
def t48250 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t48250_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,2,0,0,6] [8] [] t48250 = true := by
  decide +kernel
def t48249 : CertTree := (.branch false t82125 [(3,t82126),(5,t82127),(7,t82128)])
theorem t48249_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,2,0,8,6] [] [] t48249 = true := by
  dsimp only [t48249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82125_ok,t82126_ok,t82127_ok,t82128_ok]
  decide +kernel
def t48248 : CertTree := (.branch false t82121 [(3,t82122),(5,t82123),(8,t82124)])
theorem t48248_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,2,8,0,6] [] [] t48248 = true := by
  dsimp only [t48248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82121_ok,t82122_ok,t82123_ok,t82124_ok]
  decide +kernel
def t48247 : CertTree := (.conflictDup 1 3 4 6)
theorem t48247_ok : checkTreeNode 11 72 9 [1,4,7,0,3,8,2,0,0,6] [] [] t48247 = true := by
  decide +kernel
def t48246 : CertTree := (.conflictDup 1 3 3 5)
theorem t48246_ok : checkTreeNode 11 72 9 [1,4,7,8,3,0,2,0,0,6] [] [] t48246 = true := by
  decide +kernel
def t48245 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t48245_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,2,0,0,6] [8] [] t48245 = true := by
  decide +kernel
def t48244 : CertTree := (.branch false t82117 [(2,t82118),(3,t82119),(5,t82120)])
theorem t48244_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,8,6,7] [] [] t48244 = true := by
  dsimp only [t48244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82117_ok,t82118_ok,t82119_ok,t82120_ok]
  decide +kernel
def t48243 : CertTree := (.conflictDup 4 7 8 10)
theorem t48243_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,2,0,6,7] [] [] t48243 = true := by
  decide +kernel
def t48242 : CertTree := (.branch false t82113 [(2,t82114),(5,t82115),(7,t82116)])
theorem t48242_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,2,0,6,7] [] [] t48242 = true := by
  dsimp only [t48242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82113_ok,t82114_ok,t82115_ok,t82116_ok]
  decide +kernel
def t48241 : CertTree := (.conflictDup 0 3 8 10)
theorem t48241_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,2,0,6,7] [] [] t48241 = true := by
  decide +kernel
def t48240 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t48240_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,0,6,7] [8] [] t48240 = true := by
  decide +kernel
def t48239 : CertTree := (.advance 6 8 t82112)
theorem t48239_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,7,6,8] [] [] t48239 = true := by
  dsimp only [t48239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82112_ok]
  decide +kernel
def t48238 : CertTree := (.conflictDup 4 7 7 9)
theorem t48238_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,2,7,6,0] [] [] t48238 = true := by
  decide +kernel
def t48237 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t48237_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,2,7,6,0] [] [] t48237 = true := by
  decide +kernel
def t48236 : CertTree := (.conflictDup 0 3 7 9)
theorem t48236_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,2,7,6,0] [] [] t48236 = true := by
  decide +kernel
def t48235 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48235_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,7,6,0] [8] [] t48235 = true := by
  decide +kernel
def t48234 : CertTree := (.branch false t82108 [(3,t82109),(5,t82110),(7,t82111)])
theorem t48234_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,2,0,6,8] [] [] t48234 = true := by
  dsimp only [t48234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82108_ok,t82109_ok,t82110_ok,t82111_ok]
  decide +kernel
def t48233 : CertTree := (.dual 9997 [(247,p 0xa94a48a520528e4c831468a41852082902),(185,p 0xa94a48a520528e4c831458a41852082902),(617,p 0xa94a48a520528e4c831458a41842082102),(247,p 0xa94a48a520528e44831458a41842082102),(185,p 0xa94a48a520528e44731458a41842082102),(62,p 0x5294)] [])
theorem t48233_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,2,8,6,0] [] [] t48233 = true := by
  decide +kernel
def t48232 : CertTree := (.conflictDup 1 3 4 6)
theorem t48232_ok : checkTreeNode 11 72 9 [1,4,7,0,3,8,2,0,6,0] [] [] t48232 = true := by
  decide +kernel
def t48231 : CertTree := (.conflictDup 1 3 3 5)
theorem t48231_ok : checkTreeNode 11 72 9 [1,4,7,8,3,0,2,0,6,0] [] [] t48231 = true := by
  decide +kernel
def t48230 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48230_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,2,0,6,0] [8] [] t48230 = true := by
  decide +kernel
def t48229 : CertTree := (.branch false t82103 [(2,t82104),(3,t82105),(5,t82106),(8,t82107)])
theorem t48229_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,2,6,0,7] [] [] t48229 = true := by
  dsimp only [t48229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82103_ok,t82104_ok,t82105_ok,t82106_ok,t82107_ok]
  decide +kernel
def t48228 : CertTree := (.branch false t82099 [(3,t82100),(5,t82101),(7,t82102)])
theorem t48228_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,2,0,8,7] [] [] t48228 = true := by
  dsimp only [t48228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82099_ok,t82100_ok,t82101_ok,t82102_ok]
  decide +kernel
def t48227 : CertTree := (.conflictDup 1 3 6 8)
theorem t48227_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,2,8,0,7] [] [] t48227 = true := by
  decide +kernel
def t48226 : CertTree := (.conflictDup 1 3 5 7)
theorem t48226_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,2,0,0,7] [] [] t48226 = true := by
  decide +kernel
def t48225 : CertTree := (.conflictDup 0 3 3 5)
theorem t48225_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,2,0,0,7] [] [] t48225 = true := by
  decide +kernel
def t48224 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t48224_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,2,0,0,7] [8] [] t48224 = true := by
  decide +kernel
def t48223 : CertTree := (.branch false t82095 [(3,t82096),(5,t82097),(7,t82098)])
theorem t48223_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,2,0,7,8] [] [] t48223 = true := by
  dsimp only [t48223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82095_ok,t82096_ok,t82097_ok,t82098_ok]
  decide +kernel
def t48222 : CertTree := (.conflictDup 1 3 6 8)
theorem t48222_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,2,8,7,0] [] [] t48222 = true := by
  decide +kernel
def t48221 : CertTree := (.conflictDup 1 3 5 7)
theorem t48221_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,2,0,7,0] [] [] t48221 = true := by
  decide +kernel
def t48220 : CertTree := (.conflictDup 0 3 3 5)
theorem t48220_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,2,0,7,0] [] [] t48220 = true := by
  decide +kernel
def t48219 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48219_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,2,0,7,0] [8] [] t48219 = true := by
  decide +kernel
def t24350 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24350_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,2,7,6,5] [] [] t24350 = true := by
  decide +kernel
def t24349 : CertTree := (.branch false t48285 [(1,t48286),(3,t48287),(7,t48288)])
theorem t24349_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,2,0,6,5] [] [] t24349 = true := by
  dsimp only [t24349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48285_ok,t48286_ok,t48287_ok,t48288_ok]
  decide +kernel
def t24348 : CertTree := (.conflictDup 2 4 8 10)
theorem t24348_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,2,0,6,5] [] [] t24348 = true := by
  decide +kernel
def t24347 : CertTree := (.conflictDup 1 3 8 10)
theorem t24347_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,2,0,6,5] [] [] t24347 = true := by
  decide +kernel
def t24346 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24346_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,2,0,6,5] [7] [] t24346 = true := by
  decide +kernel
def t24345 : CertTree := (.branch false t48280 [(3,t48281),(5,t48282),(7,t48283),(8,t48284)])
theorem t24345_ok : checkTreeNode 11 72 8 [1,6,4,0,3,0,2,0,0,5] [] [] t24345 = true := by
  dsimp only [t24345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48280_ok,t48281_ok,t48282_ok,t48283_ok,t48284_ok]
  decide +kernel
def t24344 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24344_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,2,7,5,6] [] [] t24344 = true := by
  decide +kernel
def t24343 : CertTree := (.dual 10004 [(81,p 0x2a520e290614828f1c831e3882),(645,p 0x2a520e290612828f1c83162882),(968,p 0x22420e10840e1882)] [])
theorem t24343_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,2,0,5,6] [] [] t24343 = true := by
  decide +kernel
def t24342 : CertTree := (.conflictDup 2 4 8 10)
theorem t24342_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,2,0,5,6] [] [] t24342 = true := by
  decide +kernel
def t24341 : CertTree := (.conflictDup 1 3 8 10)
theorem t24341_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,2,0,5,6] [] [] t24341 = true := by
  decide +kernel
def t24340 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24340_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,2,0,5,6] [7] [] t24340 = true := by
  decide +kernel
def t24339 : CertTree := (.branch false t48275 [(3,t48276),(5,t48277),(7,t48278),(9,t48279)])
theorem t24339_ok : checkTreeNode 11 72 8 [1,6,4,0,3,0,2,0,5,0] [] [] t24339 = true := by
  dsimp only [t24339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48275_ok,t48276_ok,t48277_ok,t48278_ok,t48279_ok]
  decide +kernel
def t24338 : CertTree := (.branch false t48270 [(3,t48271),(5,t48272),(7,t48273),(8,t48274)])
theorem t24338_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,2,0,0,7] [] [] t24338 = true := by
  dsimp only [t24338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48270_ok,t48271_ok,t48272_ok,t48273_ok,t48274_ok]
  decide +kernel
def t24337 : CertTree := (.branch false t48265 [(3,t48266),(5,t48267),(7,t48268),(9,t48269)])
theorem t24337_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,2,0,7,0] [] [] t24337 = true := by
  dsimp only [t24337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48265_ok,t48266_ok,t48267_ok,t48268_ok,t48269_ok]
  decide +kernel
def t24336 : CertTree := (.conflictDup 1 3 6 8)
theorem t24336_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,2,7,0,0] [] [] t24336 = true := by
  decide +kernel
def t24335 : CertTree := (.conflictDup 1 3 5 7)
theorem t24335_ok : checkTreeNode 11 72 8 [1,5,4,0,3,7,2,0,0,0] [] [] t24335 = true := by
  decide +kernel
def t24334 : CertTree := (.conflictDup 0 3 3 5)
theorem t24334_ok : checkTreeNode 11 72 8 [1,5,4,7,3,0,2,0,0,0] [] [] t24334 = true := by
  decide +kernel
def t24333 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24333_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,2,0,0,0] [7] [] t24333 = true := by
  decide +kernel
def t24332 : CertTree := (.branch false t48260 [(2,t48261),(3,t48262),(5,t48263),(7,t48264)])
theorem t24332_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,0,7,6] [] [] t24332 = true := by
  dsimp only [t24332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48260_ok,t48261_ok,t48262_ok,t48263_ok,t48264_ok]
  decide +kernel
def t24331 : CertTree := (.branch false t48255 [(2,t48256),(3,t48257),(5,t48258),(8,t48259)])
theorem t24331_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,7,0,6] [] [] t24331 = true := by
  dsimp only [t24331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48255_ok,t48256_ok,t48257_ok,t48258_ok,t48259_ok]
  decide +kernel
def t24330 : CertTree := (.dual 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] [])
theorem t24330_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,2,0,0,6] [] [] t24330 = true := by
  decide +kernel
def t24329 : CertTree := (.branch false t48250 [(2,t48251),(5,t48252),(7,t48253),(8,t48254)])
theorem t24329_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,2,0,0,6] [] [] t24329 = true := by
  dsimp only [t24329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48250_ok,t48251_ok,t48252_ok,t48253_ok,t48254_ok]
  decide +kernel
def t24328 : CertTree := (.branch false t48245 [(3,t48246),(5,t48247),(7,t48248),(8,t48249)])
theorem t24328_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,2,0,0,6] [] [] t24328 = true := by
  dsimp only [t24328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48245_ok,t48246_ok,t48247_ok,t48248_ok,t48249_ok]
  decide +kernel
def t24327 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t24327_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,0,0,6] [7] [] t24327 = true := by
  decide +kernel
def t24326 : CertTree := (.branch false t48240 [(2,t48241),(3,t48242),(5,t48243),(7,t48244)])
theorem t24326_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,0,6,7] [] [] t24326 = true := by
  dsimp only [t24326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48240_ok,t48241_ok,t48242_ok,t48243_ok,t48244_ok]
  decide +kernel
def t24325 : CertTree := (.branch false t48235 [(2,t48236),(3,t48237),(5,t48238),(9,t48239)])
theorem t24325_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,7,6,0] [] [] t24325 = true := by
  dsimp only [t24325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48235_ok,t48236_ok,t48237_ok,t48238_ok,t48239_ok]
  decide +kernel
def t24324 : CertTree := (.dual 4999 [(220,p 0x1529492a520e29061482913c718838c2),(63,p 0x1529492a520e250612828f1c318818c2),(503,p 0x54a524990838b1c318818c2)] [])
theorem t24324_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,2,0,6,0] [] [] t24324 = true := by
  decide +kernel
def t24323 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t24323_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,2,0,6,0] [] [] t24323 = true := by
  decide +kernel
def t24322 : CertTree := (.branch false t48230 [(3,t48231),(5,t48232),(7,t48233),(9,t48234)])
theorem t24322_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,2,0,6,0] [] [] t24322 = true := by
  dsimp only [t24322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48230_ok,t48231_ok,t48232_ok,t48233_ok,t48234_ok]
  decide +kernel
def t24321 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t24321_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,0,6,0] [7] [] t24321 = true := by
  decide +kernel
def t24320 : CertTree := (.advance 6 8 t48229)
theorem t24320_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,6,0,7] [] [] t24320 = true := by
  dsimp only [t24320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48229_ok]
  decide +kernel
def t24319 : CertTree := (.dual 3333 [(204,p 0x15294914a40a51c992628f2c518828c2),(136,p 0x15294914a40a51c990628b2c518828c2),(68,p 0x15294914a40a51c88e628b24318818c2),(1701,p 0x5294)] [])
theorem t24319_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,6,7,0] [] [] t24319 = true := by
  decide +kernel
def t24318 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t24318_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,2,6,0,0] [] [] t24318 = true := by
  decide +kernel
def t24317 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e4c731439882c518820c2),(666,p 0x1554a4a0524e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t24317_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,2,6,0,0] [] [] t24317 = true := by
  decide +kernel
def t24316 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t24316_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,2,6,0,0] [] [] t24316 = true := by
  decide +kernel
def t24315 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24315_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,2,6,0,0] [7] [] t24315 = true := by
  decide +kernel
def t24314 : CertTree := (.branch false t48224 [(3,t48225),(5,t48226),(7,t48227),(8,t48228)])
theorem t24314_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,2,0,0,7] [] [] t24314 = true := by
  dsimp only [t24314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48224_ok,t48225_ok,t48226_ok,t48227_ok,t48228_ok]
  decide +kernel
def t24313 : CertTree := (.branch false t48219 [(3,t48220),(5,t48221),(7,t48222),(9,t48223)])
theorem t24313_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,2,0,7,0] [] [] t24313 = true := by
  dsimp only [t24313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48219_ok,t48220_ok,t48221_ok,t48222_ok,t48223_ok]
  decide +kernel
def t24312 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t24312_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,2,7,0,0] [] [] t24312 = true := by
  decide +kernel
def t24311 : CertTree := (.conflictDup 1 3 4 6)
theorem t24311_ok : checkTreeNode 11 72 8 [1,4,6,0,3,7,2,0,0,0] [] [] t24311 = true := by
  decide +kernel
def t24310 : CertTree := (.conflictDup 1 3 3 5)
theorem t24310_ok : checkTreeNode 11 72 8 [1,4,6,7,3,0,2,0,0,0] [] [] t24310 = true := by
  decide +kernel
def t24309 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t24309_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,2,0,0,0] [7] [] t24309 = true := by
  decide +kernel
def t9701 : CertTree := (.branch false t24346 [(1,t24347),(3,t24348),(5,t24349),(7,t24350)])
theorem t9701_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,2,0,6,5] [] [] t9701 = true := by
  dsimp only [t9701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24346_ok,t24347_ok,t24348_ok,t24349_ok,t24350_ok]
  decide +kernel
def t9700 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t9700_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,2,6,0,5] [] [] t9700 = true := by
  decide +kernel
def t9699 : CertTree := (.dual 10000 [(789,p 0xaaa520e290612828f1c83162882),(395,p 0xaa2420e10840e1882),(132,p 0x2a421010840e1882),(395,p 0x1521080e1882)] [])
theorem t9699_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,2,0,0,5] [] [] t9699 = true := by
  decide +kernel
def t9698 : CertTree := (.dual 10002 [(526,p 0xaaa520e4c831439881cc3162882),(527,p 0x555290722398a18c4162882),(263,p 0x2aa94838f1cc5122082)] [])
theorem t9698_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,2,0,0,5] [] [] t9698 = true := by
  decide +kernel
def t9697 : CertTree := (.advance 0 2 t24345)
theorem t9697_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,2,0,0,5] [] [] t9697 = true := by
  dsimp only [t9697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24345_ok]
  decide +kernel
def t9696 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t9696_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,2,0,0,5] [6] [] t9696 = true := by
  decide +kernel
def t9695 : CertTree := (.branch false t24340 [(1,t24341),(3,t24342),(5,t24343),(7,t24344)])
theorem t9695_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,2,0,5,6] [] [] t9695 = true := by
  dsimp only [t9695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24340_ok,t24341_ok,t24342_ok,t24343_ok,t24344_ok]
  decide +kernel
def t9694 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t9694_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,2,6,5,0] [] [] t9694 = true := by
  decide +kernel
def t9693 : CertTree := (.dual 9998 [(637,p 0x1529492a520e290614828f1c831a3082),(196,p 0x54a524a94838a418520a1c840e1882),(294,p 0x2a529210840a1082),(1128,p 0x1529490a1082)] [])
theorem t9693_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,2,0,5,0] [] [] t9693 = true := by
  decide +kernel
def t9692 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9692_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,2,0,5,0] [] [] t9692 = true := by
  decide +kernel
def t9691 : CertTree := (.advance 0 2 t24339)
theorem t9691_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,2,0,5,0] [] [] t9691 = true := by
  dsimp only [t9691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24339_ok]
  decide +kernel
def t9690 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t9690_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,2,0,5,0] [6] [] t9690 = true := by
  decide +kernel
def t9689 : CertTree := (.branch false t24333 [(3,t24334),(5,t24335),(7,t24336),(8,t24337),(9,t24338)])
theorem t9689_ok : checkTreeNode 11 72 7 [1,5,4,0,3,0,2,0,0,0] [] [] t9689 = true := by
  dsimp only [t9689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24333_ok,t24334_ok,t24335_ok,t24336_ok,t24337_ok,t24338_ok]
  decide +kernel
def t9688 : CertTree := (.branch false t24327 [(2,t24328),(3,t24329),(5,t24330),(7,t24331),(8,t24332)])
theorem t9688_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,2,0,0,6] [] [] t9688 = true := by
  dsimp only [t9688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24327_ok,t24328_ok,t24329_ok,t24330_ok,t24331_ok,t24332_ok]
  decide +kernel
def t9687 : CertTree := (.branch false t24321 [(2,t24322),(3,t24323),(5,t24324),(7,t24325),(9,t24326)])
theorem t9687_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,2,0,6,0] [] [] t9687 = true := by
  dsimp only [t9687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24321_ok,t24322_ok,t24323_ok,t24324_ok,t24325_ok,t24326_ok]
  decide +kernel
def t9686 : CertTree := (.branch false t24315 [(2,t24316),(3,t24317),(5,t24318),(8,t24319),(9,t24320)])
theorem t9686_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,2,6,0,0] [] [] t9686 = true := by
  dsimp only [t9686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24315_ok,t24316_ok,t24317_ok,t24318_ok,t24319_ok,t24320_ok]
  decide +kernel
def t9685 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t9685_ok : checkTreeNode 11 72 7 [1,4,0,0,3,6,2,0,0,0] [] [] t9685 = true := by
  decide +kernel
def t9684 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t9684_ok : checkTreeNode 11 72 7 [1,4,0,6,3,0,2,0,0,0] [] [] t9684 = true := by
  decide +kernel
def t9683 : CertTree := (.branch false t24309 [(3,t24310),(5,t24311),(7,t24312),(8,t24313),(9,t24314)])
theorem t9683_ok : checkTreeNode 11 72 7 [1,4,6,0,3,0,2,0,0,0] [] [] t9683 = true := by
  dsimp only [t9683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24309_ok,t24310_ok,t24311_ok,t24312_ok,t24313_ok,t24314_ok]
  decide +kernel
def t9682 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t9682_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,2,0,0,0] [6] [] t9682 = true := by
  decide +kernel
def t2992 : CertTree := (.branch false t9696 [(1,t9697),(3,t9698),(5,t9699),(7,t9700),(8,t9701)])
theorem t2992_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,2,0,0,5] [] [] t2992 = true := by
  dsimp only [t2992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9696_ok,t9697_ok,t9698_ok,t9699_ok,t9700_ok,t9701_ok]
  decide +kernel
def t2991 : CertTree := (.branch false t9690 [(1,t9691),(3,t9692),(5,t9693),(7,t9694),(9,t9695)])
theorem t2991_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,2,0,5,0] [] [] t2991 = true := by
  dsimp only [t2991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9690_ok,t9691_ok,t9692_ok,t9693_ok,t9694_ok,t9695_ok]
  decide +kernel
def t2990 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2990_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,2,5,0,0] [] [] t2990 = true := by
  decide +kernel
def t2989 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2989_ok : checkTreeNode 11 72 6 [1,0,4,0,3,5,2,0,0,0] [] [] t2989 = true := by
  decide +kernel
def t2988 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2988_ok : checkTreeNode 11 72 6 [1,0,4,5,3,0,2,0,0,0] [] [] t2988 = true := by
  decide +kernel
def t2987 : CertTree := (.advance 0 2 t9689)
theorem t2987_ok : checkTreeNode 11 72 6 [1,5,4,0,3,0,2,0,0,0] [] [] t2987 = true := by
  dsimp only [t2987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9689_ok]
  decide +kernel
def t2986 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2986_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,2,0,0,0] [5] [] t2986 = true := by
  decide +kernel
def t2985 : CertTree := (.branch false t9682 [(2,t9683),(3,t9684),(5,t9685),(7,t9686),(8,t9687),(9,t9688)])
theorem t2985_ok : checkTreeNode 11 72 6 [1,4,0,0,3,0,2,0,0,0] [] [] t2985 = true := by
  dsimp only [t2985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9682_ok,t9683_ok,t9684_ok,t9685_ok,t9686_ok,t9687_ok,t9688_ok]
  decide +kernel
def t638 : CertTree := (.branch false t2986 [(1,t2987),(3,t2988),(5,t2989),(7,t2990),(8,t2991),(9,t2992)])
theorem t638_ok : checkTreeNode 11 72 5 [1,0,4,0,3,0,2,0,0,0] [] [] t638 = true := by
  dsimp only [t638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2986_ok,t2987_ok,t2988_ok,t2989_ok,t2990_ok,t2991_ok,t2992_ok]
  decide +kernel
def t637 : CertTree := (.advance 0 2 t2985)
theorem t637_ok : checkTreeNode 11 72 5 [1,4,0,0,3,0,2,0,0,0] [] [] t637 = true := by
  dsimp only [t637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2985_ok]
  decide +kernel
end Pure11L72
