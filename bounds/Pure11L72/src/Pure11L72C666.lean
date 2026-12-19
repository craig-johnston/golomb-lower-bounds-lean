import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230558 : CertTree := (.conflictDup 0 3 6 10)
theorem t230558_ok : checkTreeNode 11 72 20 [1,4,19,10,2,11,7,8,6,3] [16] [] t230558 = true := by
  decide +kernel
def t230557 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230557_ok : checkTreeNode 11 72 20 [1,4,0,10,2,11,7,8,6,3] [19,16] [] t230557 = true := by
  decide +kernel
def t230366 : CertTree := (.branch false t230557 [(2,t230558)])
theorem t230366_ok : checkTreeNode 11 72 19 [1,4,0,10,2,11,7,8,6,3] [16] [] t230366 = true := by
  dsimp only [t230366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230557_ok,t230558_ok]
  decide +kernel
def t229904 : CertTree := (.conflictDup 1 5 5 10)
theorem t229904_ok : checkTreeNode 11 72 18 [1,4,17,12,2,8,11,7,6,3] [15] [] t229904 = true := by
  decide +kernel
def t229903 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229903_ok : checkTreeNode 11 72 18 [1,4,0,12,2,8,11,7,6,3] [17,15] [] t229903 = true := by
  decide +kernel
def t229902 : CertTree := (.conflictDup 2 5 6 10)
theorem t229902_ok : checkTreeNode 11 72 18 [1,4,17,8,2,12,11,7,6,3] [15] [] t229902 = true := by
  decide +kernel
def t229901 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229901_ok : checkTreeNode 11 72 18 [1,4,0,8,2,12,11,7,6,3] [17,15] [] t229901 = true := by
  decide +kernel
def t229900 : CertTree := (.advance 5 7 t230366)
theorem t229900_ok : checkTreeNode 11 72 18 [1,4,0,10,2,11,7,8,6,3] [16] [] t229900 = true := by
  dsimp only [t229900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230366_ok]
  decide +kernel
def t228641 : CertTree := (.branch false t229903 [(2,t229904)])
theorem t228641_ok : checkTreeNode 11 72 17 [1,4,0,12,2,8,11,7,6,3] [15] [] t228641 = true := by
  dsimp only [t228641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229903_ok,t229904_ok]
  decide +kernel
def t228640 : CertTree := (.branch false t229901 [(2,t229902)])
theorem t228640_ok : checkTreeNode 11 72 17 [1,4,0,8,2,12,11,7,6,3] [15] [] t228640 = true := by
  dsimp only [t228640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229901_ok,t229902_ok]
  decide +kernel
def t228639 : CertTree := (.conflictDup 0 3 6 9)
theorem t228639_ok : checkTreeNode 11 72 17 [1,4,16,10,2,11,7,8,6,3] [] [] t228639 = true := by
  decide +kernel
def t228638 : CertTree := (.advance 7 10 t229900)
theorem t228638_ok : checkTreeNode 11 72 17 [1,4,0,10,2,11,7,8,6,3] [16] [] t228638 = true := by
  dsimp only [t228638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229900_ok]
  decide +kernel
def t228637 : CertTree := (.conflictDup 1 4 6 10)
theorem t228637_ok : checkTreeNode 11 72 17 [1,4,7,16,2,13,10,8,6,3] [] [] t228637 = true := by
  decide +kernel
def t228636 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228636_ok : checkTreeNode 11 72 17 [1,4,7,0,2,13,10,8,6,3] [16] [] t228636 = true := by
  decide +kernel
def t226136 : CertTree := (.conflictDup 2 4 6 10)
theorem t226136_ok : checkTreeNode 11 72 16 [1,4,15,12,2,8,11,7,6,3] [] [] t226136 = true := by
  decide +kernel
def t226135 : CertTree := (.advance 7 10 t228641)
theorem t226135_ok : checkTreeNode 11 72 16 [1,4,0,12,2,8,11,7,6,3] [15] [] t226135 = true := by
  dsimp only [t226135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228641_ok]
  decide +kernel
def t226134 : CertTree := (.conflictDup 1 4 6 10)
theorem t226134_ok : checkTreeNode 11 72 16 [1,4,15,8,2,12,11,7,6,3] [] [] t226134 = true := by
  decide +kernel
def t226133 : CertTree := (.advance 7 10 t228640)
theorem t226133_ok : checkTreeNode 11 72 16 [1,4,0,8,2,12,11,7,6,3] [15] [] t226133 = true := by
  dsimp only [t226133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228640_ok]
  decide +kernel
def t226132 : CertTree := (.branch false t228638 [(2,t228639)])
theorem t226132_ok : checkTreeNode 11 72 16 [1,4,0,10,2,11,7,8,6,3] [] [] t226132 = true := by
  dsimp only [t226132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228638_ok,t228639_ok]
  decide +kernel
def t226131 : CertTree := (.conflictDup 0 3 7 10)
theorem t226131_ok : checkTreeNode 11 72 16 [1,4,15,8,2,12,7,11,6,3] [13] [] t226131 = true := by
  decide +kernel
def t226130 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226130_ok : checkTreeNode 11 72 16 [1,4,0,8,2,12,7,11,6,3] [15,13] [] t226130 = true := by
  decide +kernel
def t226129 : CertTree := (.branch false t228636 [(3,t228637)])
theorem t226129_ok : checkTreeNode 11 72 16 [1,4,7,0,2,13,10,8,6,3] [] [] t226129 = true := by
  dsimp only [t226129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228636_ok,t228637_ok]
  decide +kernel
def t221026 : CertTree := (.branch false t226135 [(2,t226136)])
theorem t221026_ok : checkTreeNode 11 72 15 [1,4,0,12,2,8,11,7,6,3] [] [] t221026 = true := by
  dsimp only [t221026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226135_ok,t226136_ok]
  decide +kernel
def t221025 : CertTree := (.branch false t226133 [(2,t226134)])
theorem t221025_ok : checkTreeNode 11 72 15 [1,4,0,8,2,12,11,7,6,3] [] [] t221025 = true := by
  dsimp only [t221025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226133_ok,t226134_ok]
  decide +kernel
def t221024 : CertTree := (.advance 6 8 t226132)
theorem t221024_ok : checkTreeNode 11 72 15 [1,4,0,10,2,11,7,8,6,3] [] [] t221024 = true := by
  dsimp only [t221024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226132_ok]
  decide +kernel
def t221023 : CertTree := (.branch false t226130 [(2,t226131)])
theorem t221023_ok : checkTreeNode 11 72 15 [1,4,0,8,2,12,7,11,6,3] [13] [] t221023 = true := by
  dsimp only [t221023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226130_ok,t226131_ok]
  decide +kernel
def t221022 : CertTree := (.conflictDup 4 7 7 9)
theorem t221022_ok : checkTreeNode 11 72 15 [1,4,0,8,2,11,7,14,6,3] [12] [] t221022 = true := by
  decide +kernel
def t221021 : CertTree := (.conflictDup 1 3 5 7)
theorem t221021_ok : checkTreeNode 11 72 15 [1,4,14,8,2,11,7,0,6,3] [12] [] t221021 = true := by
  decide +kernel
def t221020 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221020_ok : checkTreeNode 11 72 15 [1,4,0,8,2,11,7,0,6,3] [14,12] [] t221020 = true := by
  decide +kernel
def t221019 : CertTree := (.advance 4 6 t226129)
theorem t221019_ok : checkTreeNode 11 72 15 [1,4,7,0,2,13,10,8,6,3] [] [] t221019 = true := by
  dsimp only [t221019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226129_ok]
  decide +kernel
def t221018 : CertTree := (.conflictDup 3 5 7 9)
theorem t221018_ok : checkTreeNode 11 72 15 [1,4,7,14,2,13,8,10,6,3] [] [] t221018 = true := by
  decide +kernel
def t221017 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t221017_ok : checkTreeNode 11 72 15 [1,4,7,0,2,13,8,10,6,3] [14] [] t221017 = true := by
  decide +kernel
def t209247 : CertTree := (.advance 3 5 t221026)
theorem t209247_ok : checkTreeNode 11 72 14 [1,4,0,12,2,8,11,7,6,3] [] [] t209247 = true := by
  dsimp only [t209247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221026_ok]
  decide +kernel
def t209246 : CertTree := (.advance 4 6 t221025)
theorem t209246_ok : checkTreeNode 11 72 14 [1,4,0,8,2,12,11,7,6,3] [] [] t209246 = true := by
  dsimp only [t209246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221025_ok]
  decide +kernel
def t209245 : CertTree := (.advance 7 9 t221024)
theorem t209245_ok : checkTreeNode 11 72 14 [1,4,0,10,2,11,7,8,6,3] [] [] t209245 = true := by
  dsimp only [t209245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221024_ok]
  decide +kernel
def t209244 : CertTree := (.conflictDup 4 6 6 8)
theorem t209244_ok : checkTreeNode 11 72 14 [1,4,0,10,2,13,7,8,6,3] [11] [] t209244 = true := by
  decide +kernel
def t209243 : CertTree := (.conflictDup 1 3 7 10)
theorem t209243_ok : checkTreeNode 11 72 14 [1,4,13,10,2,0,7,8,6,3] [11] [] t209243 = true := by
  decide +kernel
def t209242 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209242_ok : checkTreeNode 11 72 14 [1,4,0,10,2,0,7,8,6,3] [13,11] [] t209242 = true := by
  decide +kernel
def t209241 : CertTree := (.conflictDup 1 3 7 9)
theorem t209241_ok : checkTreeNode 11 72 14 [1,4,13,8,2,12,7,11,6,3] [] [] t209241 = true := by
  decide +kernel
def t209240 : CertTree := (.advance 4 6 t221023)
theorem t209240_ok : checkTreeNode 11 72 14 [1,4,0,8,2,12,7,11,6,3] [13] [] t209240 = true := by
  dsimp only [t209240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221023_ok]
  decide +kernel
def t209239 : CertTree := (.conflictDup 5 7 7 10)
theorem t209239_ok : checkTreeNode 11 72 14 [1,4,0,8,2,13,7,11,6,3] [12] [] t209239 = true := by
  decide +kernel
def t209238 : CertTree := (.conflictDup 1 3 7 9)
theorem t209238_ok : checkTreeNode 11 72 14 [1,4,13,8,2,0,7,11,6,3] [12] [] t209238 = true := by
  decide +kernel
def t209237 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209237_ok : checkTreeNode 11 72 14 [1,4,0,8,2,0,7,11,6,3] [13,12] [] t209237 = true := by
  decide +kernel
def t209236 : CertTree := (.branch false t221020 [(2,t221021),(7,t221022)])
theorem t209236_ok : checkTreeNode 11 72 14 [1,4,0,8,2,11,7,0,6,3] [12] [] t209236 = true := by
  dsimp only [t209236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221020_ok,t221021_ok,t221022_ok]
  decide +kernel
def t209235 : CertTree := (.advance 7 9 t221019)
theorem t209235_ok : checkTreeNode 11 72 14 [1,4,7,0,2,13,10,8,6,3] [] [] t209235 = true := by
  dsimp only [t209235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221019_ok]
  decide +kernel
def t209234 : CertTree := (.conflictDup 0 5 6 10)
theorem t209234_ok : checkTreeNode 11 72 14 [1,4,7,13,2,0,10,8,6,3] [] [] t209234 = true := by
  decide +kernel
def t209233 : CertTree := (.dual 16 [(1,p 0x4c931468c41852082902),(3,p 0x3463142908)] [])
theorem t209233_ok : checkTreeNode 11 72 14 [1,4,7,0,2,0,10,8,6,3] [13] [] t209233 = true := by
  decide +kernel
def t209232 : CertTree := (.branch false t221017 [(3,t221018)])
theorem t209232_ok : checkTreeNode 11 72 14 [1,4,7,0,2,13,8,10,6,3] [] [] t209232 = true := by
  dsimp only [t209232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221017_ok,t221018_ok]
  decide +kernel
def t209231 : CertTree := (.conflictDup 0 5 6 10)
theorem t209231_ok : checkTreeNode 11 72 14 [1,4,7,13,2,0,8,10,6,3] [] [] t209231 = true := by
  decide +kernel
def t209230 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t209230_ok : checkTreeNode 11 72 14 [1,4,7,0,2,0,8,10,6,3] [13] [] t209230 = true := by
  decide +kernel
def t209229 : CertTree := (.conflictDup 3 6 6 8)
theorem t209229_ok : checkTreeNode 11 72 14 [1,4,0,10,2,7,13,6,8,3] [] [] t209229 = true := by
  decide +kernel
def t209228 : CertTree := (.conflictDup 1 3 7 10)
theorem t209228_ok : checkTreeNode 11 72 14 [1,4,13,10,2,7,0,6,8,3] [] [] t209228 = true := by
  decide +kernel
def t209227 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t209227_ok : checkTreeNode 11 72 14 [1,4,0,10,2,7,0,6,8,3] [13] [] t209227 = true := by
  decide +kernel
def t209226 : CertTree := (.conflictDup 3 6 6 8)
theorem t209226_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,13,6,8,3] [] [] t209226 = true := by
  decide +kernel
def t209225 : CertTree := (.conflictDup 1 3 7 10)
theorem t209225_ok : checkTreeNode 11 72 14 [1,4,13,7,2,10,0,6,8,3] [] [] t209225 = true := by
  decide +kernel
def t209224 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t209224_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,0,6,8,3] [13] [] t209224 = true := by
  decide +kernel
def t209223 : CertTree := (.conflictDup 4 7 7 9)
theorem t209223_ok : checkTreeNode 11 72 14 [1,4,7,0,2,8,9,6,13,3] [] [] t209223 = true := by
  decide +kernel
def t209222 : CertTree := (.conflictDup 3 5 6 8)
theorem t209222_ok : checkTreeNode 11 72 14 [1,4,7,13,2,8,9,6,0,3] [] [] t209222 = true := by
  decide +kernel
def t209221 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t209221_ok : checkTreeNode 11 72 14 [1,4,7,0,2,8,9,6,0,3] [13] [] t209221 = true := by
  decide +kernel
def t186739 : CertTree := (.advance 7 9 t209247)
theorem t186739_ok : checkTreeNode 11 72 13 [1,4,0,12,2,8,11,7,6,3] [] [] t186739 = true := by
  dsimp only [t186739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209247_ok]
  decide +kernel
def t186738 : CertTree := (.conflictDup 1 3 7 10)
theorem t186738_ok : checkTreeNode 11 72 13 [1,4,12,0,2,8,11,7,6,3] [] [] t186738 = true := by
  decide +kernel
def t186737 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t186737_ok : checkTreeNode 11 72 13 [1,4,0,0,2,8,11,7,6,3] [12] [] t186737 = true := by
  decide +kernel
def t186736 : CertTree := (.advance 7 9 t209246)
theorem t186736_ok : checkTreeNode 11 72 13 [1,4,0,8,2,12,11,7,6,3] [] [] t186736 = true := by
  dsimp only [t186736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209246_ok]
  decide +kernel
def t186735 : CertTree := (.conflictDup 1 3 7 10)
theorem t186735_ok : checkTreeNode 11 72 13 [1,4,12,8,2,0,11,7,6,3] [] [] t186735 = true := by
  decide +kernel
def t186734 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t186734_ok : checkTreeNode 11 72 13 [1,4,0,8,2,0,11,7,6,3] [12] [] t186734 = true := by
  decide +kernel
def t186733 : CertTree := (.advance 4 6 t209245)
theorem t186733_ok : checkTreeNode 11 72 13 [1,4,0,10,2,11,7,8,6,3] [] [] t186733 = true := by
  dsimp only [t186733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209245_ok]
  decide +kernel
def t186732 : CertTree := (.branch false t209242 [(2,t209243),(5,t209244)])
theorem t186732_ok : checkTreeNode 11 72 13 [1,4,0,10,2,0,7,8,6,3] [11] [] t186732 = true := by
  dsimp only [t186732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209242_ok,t209243_ok,t209244_ok]
  decide +kernel
def t186731 : CertTree := (.conflictDup 3 6 7 10)
theorem t186731_ok : checkTreeNode 11 72 13 [1,4,0,11,2,8,7,12,6,3] [] [] t186731 = true := by
  decide +kernel
def t186730 : CertTree := (.conflictDup 0 3 4 7)
theorem t186730_ok : checkTreeNode 11 72 13 [1,4,12,11,2,8,7,0,6,3] [] [] t186730 = true := by
  decide +kernel
def t186729 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186729_ok : checkTreeNode 11 72 13 [1,4,0,11,2,8,7,0,6,3] [12] [] t186729 = true := by
  decide +kernel
def t186728 : CertTree := (.branch false t209240 [(2,t209241)])
theorem t186728_ok : checkTreeNode 11 72 13 [1,4,0,8,2,12,7,11,6,3] [] [] t186728 = true := by
  dsimp only [t186728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209240_ok,t209241_ok]
  decide +kernel
def t186727 : CertTree := (.conflictDup 2 4 7 10)
theorem t186727_ok : checkTreeNode 11 72 13 [1,4,12,8,2,0,7,11,6,3] [] [] t186727 = true := by
  decide +kernel
def t186726 : CertTree := (.branch false t209237 [(2,t209238),(5,t209239)])
theorem t186726_ok : checkTreeNode 11 72 13 [1,4,0,8,2,0,7,11,6,3] [12] [] t186726 = true := by
  dsimp only [t186726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209237_ok,t209238_ok,t209239_ok]
  decide +kernel
def t186725 : CertTree := (.conflictDup 3 6 7 10)
theorem t186725_ok : checkTreeNode 11 72 13 [1,4,0,8,2,11,7,12,6,3] [] [] t186725 = true := by
  decide +kernel
def t186724 : CertTree := (.conflictDup 2 4 4 7)
theorem t186724_ok : checkTreeNode 11 72 13 [1,4,12,8,2,11,7,0,6,3] [] [] t186724 = true := by
  decide +kernel
def t186723 : CertTree := (.advance 4 6 t209236)
theorem t186723_ok : checkTreeNode 11 72 13 [1,4,0,8,2,11,7,0,6,3] [12] [] t186723 = true := by
  dsimp only [t186723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209236_ok]
  decide +kernel
def t186722 : CertTree := (.conflictDup 2 5 7 10)
theorem t186722_ok : checkTreeNode 11 72 13 [1,4,11,8,2,0,7,12,6,3] [] [] t186722 = true := by
  decide +kernel
def t186721 : CertTree := (.conflictDup 2 4 5 7)
theorem t186721_ok : checkTreeNode 11 72 13 [1,4,11,8,2,12,7,0,6,3] [] [] t186721 = true := by
  decide +kernel
def t186720 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186720_ok : checkTreeNode 11 72 13 [1,4,11,8,2,0,7,0,6,3] [12] [] t186720 = true := by
  decide +kernel
def t186719 : CertTree := (.branch false t209233 [(3,t209234),(5,t209235)])
theorem t186719_ok : checkTreeNode 11 72 13 [1,4,7,0,2,0,10,8,6,3] [] [] t186719 = true := by
  dsimp only [t186719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209233_ok,t209234_ok,t209235_ok]
  decide +kernel
def t186718 : CertTree := (.branch false t209230 [(3,t209231),(5,t209232)])
theorem t186718_ok : checkTreeNode 11 72 13 [1,4,7,0,2,0,8,10,6,3] [] [] t186718 = true := by
  dsimp only [t186718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209230_ok,t209231_ok,t209232_ok]
  decide +kernel
def t186717 : CertTree := (.conflictDup 3 5 6 8)
theorem t186717_ok : checkTreeNode 11 72 13 [1,4,0,12,2,9,8,6,7,3] [] [] t186717 = true := by
  decide +kernel
def t186716 : CertTree := (.conflictDup 1 3 7 10)
theorem t186716_ok : checkTreeNode 11 72 13 [1,4,12,0,2,9,8,6,7,3] [] [] t186716 = true := by
  decide +kernel
def t186715 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186715_ok : checkTreeNode 11 72 13 [1,4,0,0,2,9,8,6,7,3] [12] [] t186715 = true := by
  decide +kernel
def t186714 : CertTree := (.conflictDup 4 6 6 8)
theorem t186714_ok : checkTreeNode 11 72 13 [1,4,0,9,2,12,8,6,7,3] [] [] t186714 = true := by
  decide +kernel
def t186713 : CertTree := (.conflictDup 1 3 7 10)
theorem t186713_ok : checkTreeNode 11 72 13 [1,4,12,9,2,0,8,6,7,3] [] [] t186713 = true := by
  decide +kernel
def t186712 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t186712_ok : checkTreeNode 11 72 13 [1,4,0,9,2,0,8,6,7,3] [12] [] t186712 = true := by
  decide +kernel
def t186711 : CertTree := (.conflictDup 5 7 8 10)
theorem t186711_ok : checkTreeNode 11 72 13 [1,4,0,9,2,8,7,6,12,3] [] [] t186711 = true := by
  decide +kernel
def t186710 : CertTree := (.conflictDup 2 4 5 8)
theorem t186710_ok : checkTreeNode 11 72 13 [1,4,12,9,2,8,7,6,0,3] [] [] t186710 = true := by
  decide +kernel
def t186709 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186709_ok : checkTreeNode 11 72 13 [1,4,0,9,2,8,7,6,0,3] [12] [] t186709 = true := by
  decide +kernel
def t186708 : CertTree := (.conflictDup 4 7 7 9)
theorem t186708_ok : checkTreeNode 11 72 13 [1,4,0,8,2,9,7,6,12,3] [] [] t186708 = true := by
  decide +kernel
def t186707 : CertTree := (.conflictDup 2 5 5 8)
theorem t186707_ok : checkTreeNode 11 72 13 [1,4,12,8,2,9,7,6,0,3] [] [] t186707 = true := by
  decide +kernel
def t186706 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186706_ok : checkTreeNode 11 72 13 [1,4,0,8,2,9,7,6,0,3] [12] [] t186706 = true := by
  decide +kernel
def t186705 : CertTree := (.branch false t209227 [(2,t209228),(6,t209229)])
theorem t186705_ok : checkTreeNode 11 72 13 [1,4,0,10,2,7,0,6,8,3] [] [] t186705 = true := by
  dsimp only [t186705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209227_ok,t209228_ok,t209229_ok]
  decide +kernel
def t186704 : CertTree := (.conflictDup 1 3 8 10)
theorem t186704_ok : checkTreeNode 11 72 13 [1,4,11,8,2,7,0,6,12,3] [] [] t186704 = true := by
  decide +kernel
def t186703 : CertTree := (.conflictDup 1 5 5 8)
theorem t186703_ok : checkTreeNode 11 72 13 [1,4,11,8,2,7,12,6,0,3] [] [] t186703 = true := by
  decide +kernel
def t186702 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t186702_ok : checkTreeNode 11 72 13 [1,4,11,8,2,7,0,6,0,3] [12] [] t186702 = true := by
  decide +kernel
def t186701 : CertTree := (.conflictDup 4 6 7 9)
theorem t186701_ok : checkTreeNode 11 72 13 [1,4,0,7,2,12,10,6,8,3] [] [] t186701 = true := by
  decide +kernel
def t186700 : CertTree := (.conflictDup 0 3 7 10)
theorem t186700_ok : checkTreeNode 11 72 13 [1,4,12,7,2,0,10,6,8,3] [] [] t186700 = true := by
  decide +kernel
def t186699 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186699_ok : checkTreeNode 11 72 13 [1,4,0,7,2,0,10,6,8,3] [12] [] t186699 = true := by
  decide +kernel
def t186698 : CertTree := (.branch false t209224 [(2,t209225),(6,t209226)])
theorem t186698_ok : checkTreeNode 11 72 13 [1,4,0,7,2,10,0,6,8,3] [] [] t186698 = true := by
  dsimp only [t186698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209224_ok,t209225_ok,t209226_ok]
  decide +kernel
def t186697 : CertTree := (.branch false t209221 [(3,t209222),(8,t209223)])
theorem t186697_ok : checkTreeNode 11 72 13 [1,4,7,0,2,8,9,6,0,3] [] [] t186697 = true := by
  dsimp only [t186697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209221_ok,t209222_ok,t209223_ok]
  decide +kernel
def t155500 : CertTree := (.conflictDup 3 5 7 9)
theorem t155500_ok : checkTreeNode 11 72 12 [1,4,0,11,2,10,8,7,6,3] [] [] t155500 = true := by
  decide +kernel
def t155499 : CertTree := (.conflictDup 0 3 7 10)
theorem t155499_ok : checkTreeNode 11 72 12 [1,4,11,0,2,10,8,7,6,3] [] [] t155499 = true := by
  decide +kernel
def t155498 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155498_ok : checkTreeNode 11 72 12 [1,4,0,0,2,10,8,7,6,3] [11] [] t155498 = true := by
  decide +kernel
def t155497 : CertTree := (.conflictDup 4 6 7 9)
theorem t155497_ok : checkTreeNode 11 72 12 [1,4,0,10,2,11,8,7,6,3] [] [] t155497 = true := by
  decide +kernel
def t155496 : CertTree := (.conflictDup 0 3 7 10)
theorem t155496_ok : checkTreeNode 11 72 12 [1,4,11,10,2,0,8,7,6,3] [] [] t155496 = true := by
  decide +kernel
def t155495 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t155495_ok : checkTreeNode 11 72 12 [1,4,0,10,2,0,8,7,6,3] [11] [] t155495 = true := by
  decide +kernel
def t155494 : CertTree := (.branch false t186737 [(2,t186738),(3,t186739)])
theorem t155494_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,11,7,6,3] [] [] t155494 = true := by
  dsimp only [t155494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186737_ok,t186738_ok,t186739_ok]
  decide +kernel
def t155493 : CertTree := (.conflictDup 3 5 7 9)
theorem t155493_ok : checkTreeNode 11 72 12 [1,4,0,11,2,8,0,7,6,3] [] [] t155493 = true := by
  decide +kernel
def t155492 : CertTree := (.conflictDup 0 3 7 10)
theorem t155492_ok : checkTreeNode 11 72 12 [1,4,11,0,2,8,0,7,6,3] [] [] t155492 = true := by
  decide +kernel
def t155491 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t155491_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,0,7,6,3] [11] [] t155491 = true := by
  decide +kernel
def t155490 : CertTree := (.branch false t186734 [(2,t186735),(5,t186736)])
theorem t155490_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,11,7,6,3] [] [] t155490 = true := by
  dsimp only [t155490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186734_ok,t186735_ok,t186736_ok]
  decide +kernel
def t155489 : CertTree := (.conflictDup 4 6 7 9)
theorem t155489_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,0,7,6,3] [] [] t155489 = true := by
  decide +kernel
def t155488 : CertTree := (.conflictDup 0 3 7 10)
theorem t155488_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,0,7,6,3] [] [] t155488 = true := by
  decide +kernel
def t155487 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t155487_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,0,7,6,3] [11] [] t155487 = true := by
  decide +kernel
def t155486 : CertTree := (.advance 3 5 t186733)
theorem t155486_ok : checkTreeNode 11 72 12 [1,4,0,10,2,11,7,8,6,3] [] [] t155486 = true := by
  dsimp only [t155486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186733_ok]
  decide +kernel
def t155485 : CertTree := (.conflictDup 2 4 6 9)
theorem t155485_ok : checkTreeNode 11 72 12 [1,4,11,10,2,0,7,8,6,3] [] [] t155485 = true := by
  decide +kernel
def t155484 : CertTree := (.advance 3 5 t186732)
theorem t155484_ok : checkTreeNode 11 72 12 [1,4,0,10,2,0,7,8,6,3] [11] [] t155484 = true := by
  dsimp only [t155484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186732_ok]
  decide +kernel
def t155483 : CertTree := (.conflictDup 4 7 7 9)
theorem t155483_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,7,11,6,3] [] [] t155483 = true := by
  decide +kernel
def t155482 : CertTree := (.branch false t186729 [(2,t186730),(7,t186731)])
theorem t155482_ok : checkTreeNode 11 72 12 [1,4,0,11,2,8,7,0,6,3] [] [] t155482 = true := by
  dsimp only [t155482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186729_ok,t186730_ok,t186731_ok]
  decide +kernel
def t155481 : CertTree := (.conflictDup 1 3 5 7)
theorem t155481_ok : checkTreeNode 11 72 12 [1,4,11,0,2,8,7,0,6,3] [] [] t155481 = true := by
  decide +kernel
def t155480 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t155480_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,7,0,6,3] [11] [] t155480 = true := by
  decide +kernel
def t155479 : CertTree := (.branch false t186726 [(2,t186727),(5,t186728)])
theorem t155479_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,7,11,6,3] [] [] t155479 = true := by
  dsimp only [t155479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186726_ok,t186727_ok,t186728_ok]
  decide +kernel
def t155478 : CertTree := (.branch false t186723 [(2,t186724),(7,t186725)])
theorem t155478_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,7,0,6,3] [] [] t155478 = true := by
  dsimp only [t155478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186723_ok,t186724_ok,t186725_ok]
  decide +kernel
def t155477 : CertTree := (.branch false t186720 [(5,t186721),(7,t186722)])
theorem t155477_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,7,0,6,3] [] [] t155477 = true := by
  dsimp only [t155477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186720_ok,t186721_ok,t186722_ok]
  decide +kernel
def t155476 : CertTree := (.dual 9 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t155476_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,7,0,6,3] [11] [] t155476 = true := by
  decide +kernel
def t155475 : CertTree := (.conflictDup 0 3 4 6)
theorem t155475_ok : checkTreeNode 11 72 12 [1,4,8,0,2,11,7,10,6,3] [] [] t155475 = true := by
  decide +kernel
def t155474 : CertTree := (.conflictDup 2 4 7 10)
theorem t155474_ok : checkTreeNode 11 72 12 [1,4,8,11,2,0,7,10,6,3] [] [] t155474 = true := by
  decide +kernel
def t155473 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t155473_ok : checkTreeNode 11 72 12 [1,4,8,0,2,0,7,10,6,3] [11] [] t155473 = true := by
  decide +kernel
def t155472 : CertTree := (.advance 0 3 t186719)
theorem t155472_ok : checkTreeNode 11 72 12 [1,4,7,0,2,0,10,8,6,3] [] [] t155472 = true := by
  dsimp only [t155472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186719_ok]
  decide +kernel
def t155471 : CertTree := (.advance 0 3 t186718)
theorem t155471_ok : checkTreeNode 11 72 12 [1,4,7,0,2,0,8,10,6,3] [] [] t155471 = true := by
  dsimp only [t155471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186718_ok]
  decide +kernel
def t155470 : CertTree := (.branch false t186715 [(2,t186716),(3,t186717)])
theorem t155470_ok : checkTreeNode 11 72 12 [1,4,0,0,2,9,8,6,7,3] [] [] t155470 = true := by
  dsimp only [t155470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186715_ok,t186716_ok,t186717_ok]
  decide +kernel
def t155469 : CertTree := (.branch false t186712 [(2,t186713),(5,t186714)])
theorem t155469_ok : checkTreeNode 11 72 12 [1,4,0,9,2,0,8,6,7,3] [] [] t155469 = true := by
  dsimp only [t155469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186712_ok,t186713_ok,t186714_ok]
  decide +kernel
def t155468 : CertTree := (.branch false t186709 [(2,t186710),(8,t186711)])
theorem t155468_ok : checkTreeNode 11 72 12 [1,4,0,9,2,8,7,6,0,3] [] [] t155468 = true := by
  dsimp only [t155468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186709_ok,t186710_ok,t186711_ok]
  decide +kernel
def t155467 : CertTree := (.conflictDup 5 7 7 10)
theorem t155467_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,7,6,9,3] [] [] t155467 = true := by
  decide +kernel
def t155466 : CertTree := (.conflictDup 1 3 7 9)
theorem t155466_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,7,6,9,3] [] [] t155466 = true := by
  decide +kernel
def t155465 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t155465_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,7,6,9,3] [11] [] t155465 = true := by
  decide +kernel
def t155464 : CertTree := (.branch false t186706 [(2,t186707),(8,t186708)])
theorem t155464_ok : checkTreeNode 11 72 12 [1,4,0,8,2,9,7,6,0,3] [] [] t155464 = true := by
  dsimp only [t155464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186706_ok,t186707_ok,t186708_ok]
  decide +kernel
def t155463 : CertTree := (.advance 3 5 t186705)
theorem t155463_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,0,6,8,3] [] [] t155463 = true := by
  dsimp only [t155463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186705_ok]
  decide +kernel
def t155462 : CertTree := (.conflictDup 3 5 8 10)
theorem t155462_ok : checkTreeNode 11 72 12 [1,4,0,11,2,7,8,6,10,3] [] [] t155462 = true := by
  decide +kernel
def t155461 : CertTree := (.conflictDup 0 3 7 9)
theorem t155461_ok : checkTreeNode 11 72 12 [1,4,11,0,2,7,8,6,10,3] [] [] t155461 = true := by
  decide +kernel
def t155460 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155460_ok : checkTreeNode 11 72 12 [1,4,0,0,2,7,8,6,10,3] [11] [] t155460 = true := by
  decide +kernel
def t155459 : CertTree := (.conflictDup 6 8 8 10)
theorem t155459_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,8,6,11,3] [] [] t155459 = true := by
  decide +kernel
def t155458 : CertTree := (.conflictDup 2 4 5 8)
theorem t155458_ok : checkTreeNode 11 72 12 [1,4,11,10,2,7,8,6,0,3] [] [] t155458 = true := by
  decide +kernel
def t155457 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155457_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,8,6,0,3] [11] [] t155457 = true := by
  decide +kernel
def t155456 : CertTree := (.conflictDup 3 6 7 9)
theorem t155456_ok : checkTreeNode 11 72 12 [1,4,0,8,2,7,0,6,11,3] [] [] t155456 = true := by
  decide +kernel
def t155455 : CertTree := (.conflictDup 3 6 6 8)
theorem t155455_ok : checkTreeNode 11 72 12 [1,4,0,8,2,7,11,6,0,3] [] [] t155455 = true := by
  decide +kernel
def t155454 : CertTree := (.branch false t186702 [(6,t186703),(8,t186704)])
theorem t155454_ok : checkTreeNode 11 72 12 [1,4,11,8,2,7,0,6,0,3] [] [] t155454 = true := by
  dsimp only [t155454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186702_ok,t186703_ok,t186704_ok]
  decide +kernel
def t155453 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t155453_ok : checkTreeNode 11 72 12 [1,4,0,8,2,7,0,6,0,3] [11] [] t155453 = true := by
  decide +kernel
def t155452 : CertTree := (.conflictDup 5 7 7 9)
theorem t155452_ok : checkTreeNode 11 72 12 [1,4,8,0,2,7,10,6,11,3] [] [] t155452 = true := by
  decide +kernel
def t155451 : CertTree := (.conflictDup 1 4 5 8)
theorem t155451_ok : checkTreeNode 11 72 12 [1,4,8,11,2,7,10,6,0,3] [] [] t155451 = true := by
  decide +kernel
def t155450 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t155450_ok : checkTreeNode 11 72 12 [1,4,8,0,2,7,10,6,0,3] [11] [] t155450 = true := by
  decide +kernel
def t155449 : CertTree := (.branch false t186699 [(2,t186700),(5,t186701)])
theorem t155449_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,10,6,8,3] [] [] t155449 = true := by
  dsimp only [t155449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186699_ok,t186700_ok,t186701_ok]
  decide +kernel
def t155448 : CertTree := (.advance 4 6 t186698)
theorem t155448_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,0,6,8,3] [] [] t155448 = true := by
  dsimp only [t155448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186698_ok]
  decide +kernel
def t155447 : CertTree := (.conflictDup 4 6 8 10)
theorem t155447_ok : checkTreeNode 11 72 12 [1,4,0,7,2,11,8,6,10,3] [] [] t155447 = true := by
  decide +kernel
def t155446 : CertTree := (.conflictDup 0 3 7 9)
theorem t155446_ok : checkTreeNode 11 72 12 [1,4,11,7,2,0,8,6,10,3] [] [] t155446 = true := by
  decide +kernel
def t155445 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t155445_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,8,6,10,3] [11] [] t155445 = true := by
  decide +kernel
def t155444 : CertTree := (.conflictDup 6 8 8 10)
theorem t155444_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,8,6,11,3] [] [] t155444 = true := by
  decide +kernel
def t155443 : CertTree := (.conflictDup 1 5 5 8)
theorem t155443_ok : checkTreeNode 11 72 12 [1,4,11,7,2,10,8,6,0,3] [] [] t155443 = true := by
  decide +kernel
def t155442 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155442_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,8,6,0,3] [11] [] t155442 = true := by
  decide +kernel
def t155441 : CertTree := (.conflictDup 3 6 7 9)
theorem t155441_ok : checkTreeNode 11 72 12 [1,4,0,7,2,8,0,6,11,3] [] [] t155441 = true := by
  decide +kernel
def t155440 : CertTree := (.conflictDup 3 6 6 8)
theorem t155440_ok : checkTreeNode 11 72 12 [1,4,0,7,2,8,11,6,0,3] [] [] t155440 = true := by
  decide +kernel
def t155439 : CertTree := (.dual 4 [(1,p 0x2a525044739839ca)] [])
theorem t155439_ok : checkTreeNode 11 72 12 [1,4,11,7,2,8,0,6,0,3] [] [] t155439 = true := by
  decide +kernel
def t155438 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t155438_ok : checkTreeNode 11 72 12 [1,4,0,7,2,8,0,6,0,3] [11] [] t155438 = true := by
  decide +kernel
def t155437 : CertTree := (.advance 0 3 t186697)
theorem t155437_ok : checkTreeNode 11 72 12 [1,4,7,0,2,8,9,6,0,3] [] [] t155437 = true := by
  dsimp only [t155437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186697_ok]
  decide +kernel
def t118014 : CertTree := (.branch false t155498 [(2,t155499),(3,t155500)])
theorem t118014_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,8,7,6,3] [] [] t118014 = true := by
  dsimp only [t118014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155498_ok,t155499_ok,t155500_ok]
  decide +kernel
def t118013 : CertTree := (.branch false t155495 [(2,t155496),(5,t155497)])
theorem t118013_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,8,7,6,3] [] [] t118013 = true := by
  dsimp only [t118013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155495_ok,t155496_ok,t155497_ok]
  decide +kernel
def t118012 : CertTree := (.conflictDup 0 3 6 8)
theorem t118012_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,8,7,6,3] [] [] t118012 = true := by
  decide +kernel
def t118011 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t118011_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,8,7,6,3] [10] [] t118011 = true := by
  decide +kernel
def t118010 : CertTree := (.branch false t155491 [(2,t155492),(3,t155493),(6,t155494)])
theorem t118010_ok : checkTreeNode 11 72 11 [1,4,0,0,2,8,0,7,6,3] [] [] t118010 = true := by
  dsimp only [t118010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155491_ok,t155492_ok,t155493_ok,t155494_ok]
  decide +kernel
def t118009 : CertTree := (.branch false t155487 [(2,t155488),(5,t155489),(6,t155490)])
theorem t118009_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,0,7,6,3] [] [] t118009 = true := by
  dsimp only [t118009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155487_ok,t155488_ok,t155489_ok,t155490_ok]
  decide +kernel
def t118008 : CertTree := (.conflictDup 5 7 7 10)
theorem t118008_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,7,8,6,3] [] [] t118008 = true := by
  decide +kernel
def t118007 : CertTree := (.branch false t155484 [(2,t155485),(5,t155486)])
theorem t118007_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,7,8,6,3] [] [] t118007 = true := by
  dsimp only [t118007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155484_ok,t155485_ok,t155486_ok]
  decide +kernel
def t118006 : CertTree := (.conflictDup 1 3 7 9)
theorem t118006_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,7,8,6,3] [] [] t118006 = true := by
  decide +kernel
def t118005 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t118005_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,7,8,6,3] [10] [] t118005 = true := by
  decide +kernel
def t118004 : CertTree := (.branch false t155480 [(2,t155481),(3,t155482),(7,t155483)])
theorem t118004_ok : checkTreeNode 11 72 11 [1,4,0,0,2,8,7,0,6,3] [] [] t118004 = true := by
  dsimp only [t118004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155480_ok,t155481_ok,t155482_ok,t155483_ok]
  decide +kernel
def t118003 : CertTree := (.branch false t155476 [(2,t155477),(5,t155478),(7,t155479)])
theorem t118003_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,7,0,6,3] [] [] t118003 = true := by
  dsimp only [t118003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155476_ok,t155477_ok,t155478_ok,t155479_ok]
  decide +kernel
def t118002 : CertTree := (.branch false t155473 [(3,t155474),(5,t155475)])
theorem t118002_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,7,10,6,3] [] [] t118002 = true := by
  dsimp only [t118002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155473_ok,t155474_ok,t155475_ok]
  decide +kernel
def t118001 : CertTree := (.conflictDup 1 3 4 6)
theorem t118001_ok : checkTreeNode 11 72 11 [1,4,8,0,2,10,7,0,6,3] [] [] t118001 = true := by
  decide +kernel
def t118000 : CertTree := (.conflictDup 1 3 3 5)
theorem t118000_ok : checkTreeNode 11 72 11 [1,4,8,10,2,0,7,0,6,3] [] [] t118000 = true := by
  decide +kernel
def t117999 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t117999_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,7,0,6,3] [10] [] t117999 = true := by
  decide +kernel
def t117998 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t117998_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,7,10,6,3] [8] [] t117998 = true := by
  decide +kernel
def t117997 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t117997_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,7,0,6,3] [8] [] t117997 = true := by
  decide +kernel
def t117996 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t117996_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,7,0,6,3] [8] [] t117996 = true := by
  decide +kernel
def t117995 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t117995_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,7,0,6,3] [8] [] t117995 = true := by
  decide +kernel
def t117994 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117994_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,7,0,6,3] [10,8] [] t117994 = true := by
  decide +kernel
def t117993 : CertTree := (.advance 1 3 t155472)
theorem t117993_ok : checkTreeNode 11 72 11 [1,4,7,0,2,0,10,8,6,3] [] [] t117993 = true := by
  dsimp only [t117993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155472_ok]
  decide +kernel
def t117992 : CertTree := (.conflictDup 0 3 4 6)
theorem t117992_ok : checkTreeNode 11 72 11 [1,4,7,0,2,10,0,8,6,3] [] [] t117992 = true := by
  decide +kernel
def t117991 : CertTree := (.conflictDup 2 4 7 10)
theorem t117991_ok : checkTreeNode 11 72 11 [1,4,7,10,2,0,0,8,6,3] [] [] t117991 = true := by
  decide +kernel
def t117990 : CertTree := (.dual 10000 [(3333,p 0x3cd18c5162106),(3334,p 0x1e318c),(3333,p 0x39ce)] [])
theorem t117990_ok : checkTreeNode 11 72 11 [1,4,7,0,2,0,0,8,6,3] [10] [] t117990 = true := by
  decide +kernel
def t117989 : CertTree := (.advance 1 3 t155471)
theorem t117989_ok : checkTreeNode 11 72 11 [1,4,7,0,2,0,8,10,6,3] [] [] t117989 = true := by
  dsimp only [t117989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155471_ok]
  decide +kernel
def t117988 : CertTree := (.conflictDup 0 3 4 6)
theorem t117988_ok : checkTreeNode 11 72 11 [1,4,7,0,2,10,8,0,6,3] [] [] t117988 = true := by
  decide +kernel
def t117987 : CertTree := (.conflictDup 0 3 3 5)
theorem t117987_ok : checkTreeNode 11 72 11 [1,4,7,10,2,0,8,0,6,3] [] [] t117987 = true := by
  decide +kernel
def t117986 : CertTree := (.dual 5 [(1,p 0x14840f18c5162106),(1,p 0x4a103463142908)] [])
theorem t117986_ok : checkTreeNode 11 72 11 [1,4,7,0,2,0,8,0,6,3] [10] [] t117986 = true := by
  decide +kernel
def t117985 : CertTree := (.advance 4 6 t155470)
theorem t117985_ok : checkTreeNode 11 72 11 [1,4,0,0,2,9,8,6,7,3] [] [] t117985 = true := by
  dsimp only [t117985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155470_ok]
  decide +kernel
def t117984 : CertTree := (.advance 3 5 t155469)
theorem t117984_ok : checkTreeNode 11 72 11 [1,4,0,9,2,0,8,6,7,3] [] [] t117984 = true := by
  dsimp only [t117984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155469_ok]
  decide +kernel
def t117983 : CertTree := (.advance 3 5 t155468)
theorem t117983_ok : checkTreeNode 11 72 11 [1,4,0,9,2,8,7,6,0,3] [] [] t117983 = true := by
  dsimp only [t117983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155468_ok]
  decide +kernel
def t117982 : CertTree := (.branch false t155465 [(2,t155466),(5,t155467)])
theorem t117982_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,7,6,9,3] [] [] t117982 = true := by
  dsimp only [t117982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155465_ok,t155466_ok,t155467_ok]
  decide +kernel
def t117981 : CertTree := (.advance 4 6 t155464)
theorem t117981_ok : checkTreeNode 11 72 11 [1,4,0,8,2,9,7,6,0,3] [] [] t117981 = true := by
  dsimp only [t117981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155464_ok]
  decide +kernel
def t117980 : CertTree := (.conflictDup 5 7 7 10)
theorem t117980_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,10,6,8,3] [] [] t117980 = true := by
  decide +kernel
def t117979 : CertTree := (.advance 8 10 t155463)
theorem t117979_ok : checkTreeNode 11 72 11 [1,4,0,10,2,7,0,6,8,3] [] [] t117979 = true := by
  dsimp only [t117979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155463_ok]
  decide +kernel
def t117978 : CertTree := (.conflictDup 1 3 7 9)
theorem t117978_ok : checkTreeNode 11 72 11 [1,4,10,0,2,7,0,6,8,3] [] [] t117978 = true := by
  decide +kernel
def t117977 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t117977_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,0,6,8,3] [10] [] t117977 = true := by
  decide +kernel
def t117976 : CertTree := (.branch false t155460 [(2,t155461),(3,t155462)])
theorem t117976_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,8,6,10,3] [] [] t117976 = true := by
  dsimp only [t117976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155460_ok,t155461_ok,t155462_ok]
  decide +kernel
def t117975 : CertTree := (.branch false t155457 [(2,t155458),(8,t155459)])
theorem t117975_ok : checkTreeNode 11 72 11 [1,4,0,10,2,7,8,6,0,3] [] [] t117975 = true := by
  dsimp only [t117975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155457_ok,t155458_ok,t155459_ok]
  decide +kernel
def t117974 : CertTree := (.conflictDup 1 3 6 8)
theorem t117974_ok : checkTreeNode 11 72 11 [1,4,10,0,2,7,8,6,0,3] [] [] t117974 = true := by
  decide +kernel
def t117973 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117973_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,8,6,0,3] [10] [] t117973 = true := by
  decide +kernel
def t117972 : CertTree := (.branch false t155453 [(2,t155454),(6,t155455),(8,t155456)])
theorem t117972_ok : checkTreeNode 11 72 11 [1,4,0,8,2,7,0,6,0,3] [] [] t117972 = true := by
  dsimp only [t117972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155453_ok,t155454_ok,t155455_ok,t155456_ok]
  decide +kernel
def t117971 : CertTree := (.conflictDup 0 3 8 10)
theorem t117971_ok : checkTreeNode 11 72 11 [1,4,8,0,2,7,0,6,10,3] [] [] t117971 = true := by
  decide +kernel
def t117970 : CertTree := (.branch false t155450 [(3,t155451),(8,t155452)])
theorem t117970_ok : checkTreeNode 11 72 11 [1,4,8,0,2,7,10,6,0,3] [] [] t117970 = true := by
  dsimp only [t117970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155450_ok,t155451_ok,t155452_ok]
  decide +kernel
def t117969 : CertTree := (.conflictDup 1 3 3 5)
theorem t117969_ok : checkTreeNode 11 72 11 [1,4,8,10,2,7,0,6,0,3] [] [] t117969 = true := by
  decide +kernel
def t117968 : CertTree := (.dual 9999 [(833,p 0x54a4a0990730839468c41852082902),(1667,p 0x14948739c2108),(2500,p 0x94a439ce)] [])
theorem t117968_ok : checkTreeNode 11 72 11 [1,4,8,0,2,7,0,6,0,3] [10] [] t117968 = true := by
  decide +kernel
def t117967 : CertTree := (.advance 8 10 t155449)
theorem t117967_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,10,6,8,3] [] [] t117967 = true := by
  dsimp only [t117967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155449_ok]
  decide +kernel
def t117966 : CertTree := (.advance 8 10 t155448)
theorem t117966_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,0,6,8,3] [] [] t117966 = true := by
  dsimp only [t117966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155448_ok]
  decide +kernel
def t117965 : CertTree := (.conflictDup 2 4 7 10)
theorem t117965_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,0,6,8,3] [] [] t117965 = true := by
  decide +kernel
def t117964 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t117964_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,0,6,8,3] [10] [] t117964 = true := by
  decide +kernel
def t117963 : CertTree := (.branch false t155445 [(2,t155446),(5,t155447)])
theorem t117963_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,8,6,10,3] [] [] t117963 = true := by
  dsimp only [t117963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155445_ok,t155446_ok,t155447_ok]
  decide +kernel
def t117962 : CertTree := (.branch false t155442 [(2,t155443),(8,t155444)])
theorem t117962_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,8,6,0,3] [] [] t117962 = true := by
  dsimp only [t117962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155442_ok,t155443_ok,t155444_ok]
  decide +kernel
def t117961 : CertTree := (.conflictDup 1 3 6 8)
theorem t117961_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,8,6,0,3] [] [] t117961 = true := by
  decide +kernel
def t117960 : CertTree := (.dual 10002 [(370,p 0x54a4a0524e4c8314418834618830c2),(618,p 0x54a4a0524e44731439882c518828c2),(61,p 0x2a4a503463143188),(247,p 0x5494a0318c),(432,p 0xa4a4318c),(309,p 0x5252),(1296,p 0x4a52)] [])
theorem t117960_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,8,6,0,3] [10] [] t117960 = true := by
  decide +kernel
def t117959 : CertTree := (.branch false t155438 [(2,t155439),(6,t155440),(8,t155441)])
theorem t117959_ok : checkTreeNode 11 72 11 [1,4,0,7,2,8,0,6,0,3] [] [] t117959 = true := by
  dsimp only [t117959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155438_ok,t155439_ok,t155440_ok,t155441_ok]
  decide +kernel
def t117958 : CertTree := (.advance 1 3 t155437)
theorem t117958_ok : checkTreeNode 11 72 11 [1,4,7,0,2,8,9,6,0,3] [] [] t117958 = true := by
  dsimp only [t117958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155437_ok]
  decide +kernel
def t79479 : CertTree := (.branch false t118011 [(2,t118012),(3,t118013),(5,t118014)])
theorem t79479_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,8,7,6,3] [] [] t79479 = true := by
  dsimp only [t79479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118011_ok,t118012_ok,t118013_ok,t118014_ok]
  decide +kernel
def t79478 : CertTree := (.advance 4 6 t118010)
theorem t79478_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,0,7,6,3] [] [] t79478 = true := by
  dsimp only [t79478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118010_ok]
  decide +kernel
def t79477 : CertTree := (.advance 3 5 t118009)
theorem t79477_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,0,7,6,3] [] [] t79477 = true := by
  dsimp only [t79477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118009_ok]
  decide +kernel
def t79476 : CertTree := (.branch false t118005 [(2,t118006),(3,t118007),(5,t118008)])
theorem t79476_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,7,8,6,3] [] [] t79476 = true := by
  dsimp only [t79476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118005_ok,t118006_ok,t118007_ok,t118008_ok]
  decide +kernel
def t79475 : CertTree := (.advance 4 6 t118004)
theorem t79475_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,7,0,6,3] [] [] t79475 = true := by
  dsimp only [t79475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118004_ok]
  decide +kernel
def t79474 : CertTree := (.advance 3 5 t118003)
theorem t79474_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,7,0,6,3] [] [] t79474 = true := by
  dsimp only [t79474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118003_ok]
  decide +kernel
def t79473 : CertTree := (.branch false t117999 [(3,t118000),(5,t118001),(7,t118002)])
theorem t79473_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,7,0,6,3] [] [] t79473 = true := by
  dsimp only [t79473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117999_ok,t118000_ok,t118001_ok,t118002_ok]
  decide +kernel
def t79472 : CertTree := (.branch false t117994 [(2,t117995),(3,t117996),(5,t117997),(7,t117998)])
theorem t79472_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,7,0,6,3] [8] [] t79472 = true := by
  dsimp only [t79472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117994_ok,t117995_ok,t117996_ok,t117997_ok,t117998_ok]
  decide +kernel
def t79471 : CertTree := (.branch false t117990 [(3,t117991),(5,t117992),(6,t117993)])
theorem t79471_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,0,8,6,3] [] [] t79471 = true := by
  dsimp only [t79471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117990_ok,t117991_ok,t117992_ok,t117993_ok]
  decide +kernel
def t79470 : CertTree := (.branch false t117986 [(3,t117987),(5,t117988),(7,t117989)])
theorem t79470_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,8,0,6,3] [] [] t79470 = true := by
  dsimp only [t79470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117986_ok,t117987_ok,t117988_ok,t117989_ok]
  decide +kernel
def t79469 : CertTree := (.advance 8 10 t117985)
theorem t79469_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,8,6,7,3] [] [] t79469 = true := by
  dsimp only [t79469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117985_ok]
  decide +kernel
def t79468 : CertTree := (.advance 8 10 t117984)
theorem t79468_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,8,6,7,3] [] [] t79468 = true := by
  dsimp only [t79468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117984_ok]
  decide +kernel
def t79467 : CertTree := (.conflictDup 1 3 7 9)
theorem t79467_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,8,6,7,3] [] [] t79467 = true := by
  decide +kernel
def t79466 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t79466_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,8,6,7,3] [9] [] t79466 = true := by
  decide +kernel
def t79465 : CertTree := (.conflictDup 4 6 8 10)
theorem t79465_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,7,6,8,3] [] [] t79465 = true := by
  decide +kernel
def t79464 : CertTree := (.conflictDup 3 5 8 10)
theorem t79464_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,7,6,8,3] [] [] t79464 = true := by
  decide +kernel
def t79463 : CertTree := (.conflictDup 0 3 7 9)
theorem t79463_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,7,6,8,3] [] [] t79463 = true := by
  decide +kernel
def t79462 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t79462_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,7,6,8,3] [9] [] t79462 = true := by
  decide +kernel
def t79461 : CertTree := (.conflictDup 5 7 7 9)
theorem t79461_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,7,6,9,3] [] [] t79461 = true := by
  decide +kernel
def t79460 : CertTree := (.advance 4 6 t117983)
theorem t79460_ok : checkTreeNode 11 72 10 [1,4,0,9,2,8,7,6,0,3] [] [] t79460 = true := by
  dsimp only [t79460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117983_ok]
  decide +kernel
def t79459 : CertTree := (.conflictDup 1 3 6 8)
theorem t79459_ok : checkTreeNode 11 72 10 [1,4,9,0,2,8,7,6,0,3] [] [] t79459 = true := by
  decide +kernel
def t79458 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t79458_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,7,6,0,3] [9] [] t79458 = true := by
  decide +kernel
def t79457 : CertTree := (.advance 3 5 t117982)
theorem t79457_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,7,6,9,3] [] [] t79457 = true := by
  dsimp only [t79457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117982_ok]
  decide +kernel
def t79456 : CertTree := (.advance 3 5 t117981)
theorem t79456_ok : checkTreeNode 11 72 10 [1,4,0,8,2,9,7,6,0,3] [] [] t79456 = true := by
  dsimp only [t79456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117981_ok]
  decide +kernel
def t79455 : CertTree := (.conflictDup 1 3 6 8)
theorem t79455_ok : checkTreeNode 11 72 10 [1,4,9,8,2,0,7,6,0,3] [] [] t79455 = true := by
  decide +kernel
def t79454 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t79454_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,7,6,0,3] [9] [] t79454 = true := by
  decide +kernel
def t79453 : CertTree := (.branch false t117977 [(2,t117978),(3,t117979),(6,t117980)])
theorem t79453_ok : checkTreeNode 11 72 10 [1,4,0,0,2,7,0,6,8,3] [] [] t79453 = true := by
  dsimp only [t79453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117977_ok,t117978_ok,t117979_ok,t117980_ok]
  decide +kernel
def t79452 : CertTree := (.branch false t117973 [(2,t117974),(3,t117975),(8,t117976)])
theorem t79452_ok : checkTreeNode 11 72 10 [1,4,0,0,2,7,8,6,0,3] [] [] t79452 = true := by
  dsimp only [t79452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117973_ok,t117974_ok,t117975_ok,t117976_ok]
  decide +kernel
def t79451 : CertTree := (.advance 3 5 t117972)
theorem t79451_ok : checkTreeNode 11 72 10 [1,4,0,8,2,7,0,6,0,3] [] [] t79451 = true := by
  dsimp only [t79451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117972_ok]
  decide +kernel
def t79450 : CertTree := (.branch false t117968 [(3,t117969),(6,t117970),(8,t117971)])
theorem t79450_ok : checkTreeNode 11 72 10 [1,4,8,0,2,7,0,6,0,3] [] [] t79450 = true := by
  dsimp only [t79450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117968_ok,t117969_ok,t117970_ok,t117971_ok]
  decide +kernel
def t79449 : CertTree := (.branch false t117964 [(2,t117965),(5,t117966),(6,t117967)])
theorem t79449_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,0,6,8,3] [] [] t79449 = true := by
  dsimp only [t79449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117964_ok,t117965_ok,t117966_ok,t117967_ok]
  decide +kernel
def t79448 : CertTree := (.branch false t117960 [(2,t117961),(5,t117962),(8,t117963)])
theorem t79448_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,8,6,0,3] [] [] t79448 = true := by
  dsimp only [t79448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117960_ok,t117961_ok,t117962_ok,t117963_ok]
  decide +kernel
def t79447 : CertTree := (.advance 4 6 t117959)
theorem t79447_ok : checkTreeNode 11 72 10 [1,4,0,7,2,8,0,6,0,3] [] [] t79447 = true := by
  dsimp only [t79447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117959_ok]
  decide +kernel
def t79446 : CertTree := (.conflictDup 0 3 8 10)
theorem t79446_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,8,6,9,3] [] [] t79446 = true := by
  decide +kernel
def t79445 : CertTree := (.conflictDup 1 3 4 6)
theorem t79445_ok : checkTreeNode 11 72 10 [1,4,7,0,2,9,8,6,0,3] [] [] t79445 = true := by
  decide +kernel
def t79444 : CertTree := (.conflictDup 1 3 3 5)
theorem t79444_ok : checkTreeNode 11 72 10 [1,4,7,9,2,0,8,6,0,3] [] [] t79444 = true := by
  decide +kernel
def t79443 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79443_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,8,6,0,3] [9] [] t79443 = true := by
  decide +kernel
def t79442 : CertTree := (.conflictDup 0 3 8 10)
theorem t79442_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,0,6,9,3] [] [] t79442 = true := by
  decide +kernel
def t79441 : CertTree := (.advance 4 6 t117958)
theorem t79441_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,9,6,0,3] [] [] t79441 = true := by
  dsimp only [t79441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117958_ok]
  decide +kernel
def t79440 : CertTree := (.conflictDup 1 3 3 5)
theorem t79440_ok : checkTreeNode 11 72 10 [1,4,7,9,2,8,0,6,0,3] [] [] t79440 = true := by
  decide +kernel
def t79439 : CertTree := (.dual 9998 [(769,p 0x54a4a0a92730939478c41862083102),(1539,p 0x94a439ce)] [])
theorem t79439_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,0,6,0,3] [9] [] t79439 = true := by
  decide +kernel
def t45998 : CertTree := (.advance 8 10 t79479)
theorem t45998_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,8,7,6,3] [] [] t45998 = true := by
  dsimp only [t45998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79479_ok]
  decide +kernel
def t45997 : CertTree := (.advance 8 10 t79478)
theorem t45997_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,0,7,6,3] [] [] t45997 = true := by
  dsimp only [t45997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79478_ok]
  decide +kernel
def t45996 : CertTree := (.advance 8 10 t79477)
theorem t45996_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,0,7,6,3] [] [] t45996 = true := by
  dsimp only [t45996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79477_ok]
  decide +kernel
def t45995 : CertTree := (.conflictDup 0 3 7 9)
theorem t45995_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,0,7,6,3] [] [] t45995 = true := by
  decide +kernel
def t45994 : CertTree := (.dual 9999 [(588,p 0x2a890628d2c518828c2),(1177,p 0x2278c628b1c318818c2),(1176,p 0x3cd18c51618c6)] [])
theorem t45994_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,0,7,6,3] [8] [] t45994 = true := by
  decide +kernel
def t45993 : CertTree := (.advance 8 10 t79476)
theorem t45993_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,8,6,3] [] [] t45993 = true := by
  dsimp only [t45993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79476_ok]
  decide +kernel
def t45992 : CertTree := (.advance 8 10 t79475)
theorem t45992_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,7,0,6,3] [] [] t45992 = true := by
  dsimp only [t45992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79475_ok]
  decide +kernel
def t45991 : CertTree := (.advance 8 10 t79474)
theorem t45991_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,7,0,6,3] [] [] t45991 = true := by
  dsimp only [t45991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79474_ok]
  decide +kernel
def t45990 : CertTree := (.advance 8 10 t79473)
theorem t45990_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,7,0,6,3] [] [] t45990 = true := by
  dsimp only [t45990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79473_ok]
  decide +kernel
def t45989 : CertTree := (.advance 8 10 t79472)
theorem t45989_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,0,6,3] [8] [] t45989 = true := by
  dsimp only [t45989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79472_ok]
  decide +kernel
def t45988 : CertTree := (.advance 8 10 t79471)
theorem t45988_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,8,6,3] [] [] t45988 = true := by
  dsimp only [t45988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79471_ok]
  decide +kernel
def t45987 : CertTree := (.advance 8 10 t79470)
theorem t45987_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,8,0,6,3] [] [] t45987 = true := by
  dsimp only [t45987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79470_ok]
  decide +kernel
def t45986 : CertTree := (.dual 10000 [(3333,p 0x4c739c2908),(3334,p 0x44739c2108),(3333,p 0x39ce)] [])
theorem t45986_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,0,0,6,3] [] [] t45986 = true := by
  decide +kernel
def t45985 : CertTree := (.dual 10000 [(345,p 0x5553c73143188),(1379,p 0x2a79e318a),(1724,p 0x2679a318a),(345,p 0x2279a318a)] [])
theorem t45985_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,0,0,6,3] [] [] t45985 = true := by
  decide +kernel
def t45984 : CertTree := (.dual 10001 [(345,p 0x5553c731468a41852082902),(1379,p 0x54f3c63142908),(1724,p 0x4cf3463142908),(345,p 0x44f3463142908)] [])
theorem t45984_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,0,6,3] [8] [] t45984 = true := by
  decide +kernel
def t45983 : CertTree := (.branch false t79466 [(2,t79467),(3,t79468),(5,t79469)])
theorem t45983_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,8,6,7,3] [] [] t45983 = true := by
  dsimp only [t45983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79466_ok,t79467_ok,t79468_ok,t79469_ok]
  decide +kernel
def t45982 : CertTree := (.conflictDup 4 6 8 10)
theorem t45982_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,0,6,7,3] [] [] t45982 = true := by
  decide +kernel
def t45981 : CertTree := (.conflictDup 3 5 8 10)
theorem t45981_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,0,6,7,3] [] [] t45981 = true := by
  decide +kernel
def t45980 : CertTree := (.conflictDup 0 3 7 9)
theorem t45980_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,0,6,7,3] [] [] t45980 = true := by
  decide +kernel
def t45979 : CertTree := (.dual 9999 [(588,p 0x2a890628d2c518828c2),(1177,p 0x2278c628b1c318818c2),(1176,p 0x3cd18c51618c6)] [])
theorem t45979_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,0,6,7,3] [8] [] t45979 = true := by
  decide +kernel
def t45978 : CertTree := (.branch false t79462 [(2,t79463),(3,t79464),(5,t79465)])
theorem t45978_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,6,8,3] [] [] t45978 = true := by
  dsimp only [t45978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79462_ok,t79463_ok,t79464_ok,t79465_ok]
  decide +kernel
def t45977 : CertTree := (.branch false t79458 [(2,t79459),(3,t79460),(8,t79461)])
theorem t45977_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,7,6,0,3] [] [] t45977 = true := by
  dsimp only [t45977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79458_ok,t79459_ok,t79460_ok,t79461_ok]
  decide +kernel
def t45976 : CertTree := (.branch false t79454 [(2,t79455),(5,t79456),(8,t79457)])
theorem t45976_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,7,6,0,3] [] [] t45976 = true := by
  dsimp only [t45976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79454_ok,t79455_ok,t79456_ok,t79457_ok]
  decide +kernel
def t45975 : CertTree := (.conflictDup 0 3 6 8)
theorem t45975_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,7,6,0,3] [] [] t45975 = true := by
  decide +kernel
def t45974 : CertTree := (.dual 9998 [(256,p 0xa94940a49c992628f2c518820c2),(1026,p 0xa94940a49c88e628d2c418820c2),(256,p 0xa94940a49c88e628b1c318818c2),(257,p 0x4a52)] [])
theorem t45974_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,6,0,3] [8] [] t45974 = true := by
  decide +kernel
def t45973 : CertTree := (.advance 4 6 t79453)
theorem t45973_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,0,6,8,3] [] [] t45973 = true := by
  dsimp only [t45973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79453_ok]
  decide +kernel
def t45972 : CertTree := (.advance 4 6 t79452)
theorem t45972_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,8,6,0,3] [] [] t45972 = true := by
  dsimp only [t45972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79452_ok]
  decide +kernel
def t45971 : CertTree := (.advance 4 6 t79451)
theorem t45971_ok : checkTreeNode 11 72 9 [1,4,0,8,2,7,0,6,0,3] [] [] t45971 = true := by
  dsimp only [t45971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79451_ok]
  decide +kernel
def t45970 : CertTree := (.advance 4 6 t79450)
theorem t45970_ok : checkTreeNode 11 72 9 [1,4,8,0,2,7,0,6,0,3] [] [] t45970 = true := by
  dsimp only [t45970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79450_ok]
  decide +kernel
def t45969 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t45969_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,0,6,0,3] [8] [] t45969 = true := by
  decide +kernel
def t45968 : CertTree := (.advance 3 5 t79449)
theorem t45968_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,0,6,8,3] [] [] t45968 = true := by
  dsimp only [t45968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79449_ok]
  decide +kernel
def t45967 : CertTree := (.advance 3 5 t79448)
theorem t45967_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,8,6,0,3] [] [] t45967 = true := by
  dsimp only [t45967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79448_ok]
  decide +kernel
def t45966 : CertTree := (.advance 3 5 t79447)
theorem t45966_ok : checkTreeNode 11 72 9 [1,4,0,7,2,8,0,6,0,3] [] [] t45966 = true := by
  dsimp only [t45966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79447_ok]
  decide +kernel
def t45965 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t45965_ok : checkTreeNode 11 72 9 [1,4,8,7,2,0,0,6,0,3] [] [] t45965 = true := by
  decide +kernel
def t45964 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t45964_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,0,6,0,3] [8] [] t45964 = true := by
  decide +kernel
def t45963 : CertTree := (.conflictDup 1 3 8 10)
theorem t45963_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,6,8,3] [] [] t45963 = true := by
  decide +kernel
def t45962 : CertTree := (.branch false t79443 [(3,t79444),(5,t79445),(8,t79446)])
theorem t45962_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,8,6,0,3] [] [] t45962 = true := by
  dsimp only [t45962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79443_ok,t79444_ok,t79445_ok,t79446_ok]
  decide +kernel
def t45961 : CertTree := (.branch false t79439 [(3,t79440),(6,t79441),(8,t79442)])
theorem t45961_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,0,6,0,3] [] [] t45961 = true := by
  dsimp only [t45961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79439_ok,t79440_ok,t79441_ok,t79442_ok]
  decide +kernel
def t45960 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t45960_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,0,6,0,3] [] [] t45960 = true := by
  decide +kernel
def t45959 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t45959_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,6,0,3] [8] [] t45959 = true := by
  decide +kernel
def t22796 : CertTree := (.branch false t45994 [(2,t45995),(3,t45996),(5,t45997),(6,t45998)])
theorem t22796_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,7,6,3] [] [] t22796 = true := by
  dsimp only [t22796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45994_ok,t45995_ok,t45996_ok,t45997_ok,t45998_ok]
  decide +kernel
def t22795 : CertTree := (.branch false t45989 [(2,t45990),(3,t45991),(5,t45992),(7,t45993)])
theorem t22795_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,7,0,6,3] [] [] t22795 = true := by
  dsimp only [t22795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45989_ok,t45990_ok,t45991_ok,t45992_ok,t45993_ok]
  decide +kernel
def t22794 : CertTree := (.conflictDup 4 6 8 10)
theorem t22794_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,0,0,6,3] [] [] t22794 = true := by
  decide +kernel
def t22793 : CertTree := (.conflictDup 3 5 8 10)
theorem t22793_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,0,0,6,3] [] [] t22793 = true := by
  decide +kernel
def t22792 : CertTree := (.branch false t45984 [(3,t45985),(5,t45986),(6,t45987),(7,t45988)])
theorem t22792_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,0,0,6,3] [] [] t22792 = true := by
  dsimp only [t22792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45984_ok,t45985_ok,t45986_ok,t45987_ok,t45988_ok]
  decide +kernel
def t22791 : CertTree := (.dual 8 [(1,p 0xaa268c628b1c318818c2),(1,p 0x99e68c628b1c318818c2),(2,p 0x113cd18c51618c6)] [])
theorem t22791_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,0,6,3] [7] [] t22791 = true := by
  decide +kernel
def t22790 : CertTree := (.branch false t45979 [(2,t45980),(3,t45981),(5,t45982),(6,t45983)])
theorem t22790_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,6,7,3] [] [] t22790 = true := by
  dsimp only [t22790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45979_ok,t45980_ok,t45981_ok,t45982_ok,t45983_ok]
  decide +kernel
def t22789 : CertTree := (.branch false t45974 [(2,t45975),(3,t45976),(5,t45977),(8,t45978)])
theorem t22789_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,7,6,0,3] [] [] t22789 = true := by
  dsimp only [t22789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45974_ok,t45975_ok,t45976_ok,t45977_ok,t45978_ok]
  decide +kernel
def t22788 : CertTree := (.branch false t45969 [(2,t45970),(3,t45971),(6,t45972),(8,t45973)])
theorem t22788_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,0,6,0,3] [] [] t22788 = true := by
  dsimp only [t22788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45969_ok,t45970_ok,t45971_ok,t45972_ok,t45973_ok]
  decide +kernel
def t22787 : CertTree := (.branch false t45964 [(2,t45965),(5,t45966),(6,t45967),(8,t45968)])
theorem t22787_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,0,6,0,3] [] [] t22787 = true := by
  dsimp only [t22787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45964_ok,t45965_ok,t45966_ok,t45967_ok,t45968_ok]
  decide +kernel
def t22786 : CertTree := (.branch false t45959 [(3,t45960),(5,t45961),(6,t45962),(8,t45963)])
theorem t22786_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,0,6,0,3] [] [] t22786 = true := by
  dsimp only [t22786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45959_ok,t45960_ok,t45961_ok,t45962_ok,t45963_ok]
  decide +kernel
def t22785 : CertTree := (.dual 10001 [(695,p 0x1529282a890628f2c518828c2),(193,p 0x1529282a890628d1c318818c2),(965,p 0x1529282268c628b1c318818c2),(271,p 0x2a4a503cd18c51618c6)] [])
theorem t22785_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,6,0,3] [7] [] t22785 = true := by
  decide +kernel
def t8927 : CertTree := (.dual 8 [(1,p 0x2a52924cf1ce61a58841842082102),(2,p 0x2a52924cf1ce61a2108),(1,p 0x2a52924cf1ce6162108)] [])
theorem t8927_ok : checkTreeNode 11 72 7 [1,3,6,0,0,2,0,0,5,0] [] [] t8927 = true := by
  decide +kernel
def t8926 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t8926_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,0,5,0] [6] [] t8926 = true := by
  decide +kernel
def t8778 : CertTree := (.branch false t22791 [(2,t22792),(3,t22793),(5,t22794),(6,t22795),(7,t22796)])
theorem t8778_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,0,6,3] [] [] t8778 = true := by
  dsimp only [t8778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22791_ok,t22792_ok,t22793_ok,t22794_ok,t22795_ok,t22796_ok]
  decide +kernel
def t8777 : CertTree := (.branch false t22785 [(2,t22786),(3,t22787),(5,t22788),(6,t22789),(8,t22790)])
theorem t8777_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,6,0,3] [] [] t8777 = true := by
  dsimp only [t8777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22785_ok,t22786_ok,t22787_ok,t22788_ok,t22789_ok,t22790_ok]
  decide +kernel
end Pure11L72
