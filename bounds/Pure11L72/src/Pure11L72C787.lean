import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230143 : CertTree := (.conflictDup 0 4 6 10)
theorem t230143_ok : checkTreeNode 11 72 18 [1,12,7,8,10,4,17,6,3,2] [16] [] t230143 = true := by
  decide +kernel
def t230142 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230142_ok : checkTreeNode 11 72 18 [1,12,7,8,10,4,0,6,3,2] [17,16] [] t230142 = true := by
  decide +kernel
def t229373 : CertTree := (.conflictDup 4 6 7 9)
theorem t229373_ok : checkTreeNode 11 72 17 [1,6,8,12,10,9,4,16,3,2] [11] [] t229373 = true := by
  decide +kernel
def t229372 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229372_ok : checkTreeNode 11 72 17 [1,6,8,12,10,9,4,0,3,2] [16,11] [] t229372 = true := by
  decide +kernel
def t229371 : CertTree := (.conflictDup 2 5 6 9)
theorem t229371_ok : checkTreeNode 11 72 17 [1,13,10,7,8,4,16,6,3,2] [] [] t229371 = true := by
  decide +kernel
def t229370 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t229370_ok : checkTreeNode 11 72 17 [1,13,10,7,8,4,0,6,3,2] [16] [] t229370 = true := by
  decide +kernel
def t229369 : CertTree := (.conflictDup 2 5 6 9)
theorem t229369_ok : checkTreeNode 11 72 17 [1,13,7,10,8,4,16,6,3,2] [15] [] t229369 = true := by
  decide +kernel
def t229368 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229368_ok : checkTreeNode 11 72 17 [1,13,7,10,8,4,0,6,3,2] [16,15] [] t229368 = true := by
  decide +kernel
def t229367 : CertTree := (.conflictDup 1 4 6 10)
theorem t229367_ok : checkTreeNode 11 72 17 [1,12,7,8,10,4,16,6,3,2] [] [] t229367 = true := by
  decide +kernel
def t229366 : CertTree := (.branch false t230142 [(6,t230143)])
theorem t229366_ok : checkTreeNode 11 72 17 [1,12,7,8,10,4,0,6,3,2] [16] [] t229366 = true := by
  dsimp only [t229366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230142_ok,t230143_ok]
  decide +kernel
def t227443 : CertTree := (.branch false t229372 [(7,t229373)])
theorem t227443_ok : checkTreeNode 11 72 16 [1,6,8,12,10,9,4,0,3,2] [11] [] t227443 = true := by
  dsimp only [t227443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229372_ok,t229373_ok]
  decide +kernel
def t227442 : CertTree := (.branch false t229370 [(6,t229371)])
theorem t227442_ok : checkTreeNode 11 72 16 [1,13,10,7,8,4,0,6,3,2] [] [] t227442 = true := by
  dsimp only [t227442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229370_ok,t229371_ok]
  decide +kernel
def t227441 : CertTree := (.conflictDup 0 3 6 8)
theorem t227441_ok : checkTreeNode 11 72 16 [1,13,7,10,8,4,15,6,3,2] [] [] t227441 = true := by
  decide +kernel
def t227440 : CertTree := (.branch false t229368 [(6,t229369)])
theorem t227440_ok : checkTreeNode 11 72 16 [1,13,7,10,8,4,0,6,3,2] [15] [] t227440 = true := by
  dsimp only [t227440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229368_ok,t229369_ok]
  decide +kernel
def t227439 : CertTree := (.branch false t229366 [(6,t229367)])
theorem t227439_ok : checkTreeNode 11 72 16 [1,12,7,8,10,4,0,6,3,2] [] [] t227439 = true := by
  dsimp only [t227439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229366_ok,t229367_ok]
  decide +kernel
def t223827 : CertTree := (.conflictDup 3 5 6 9)
theorem t223827_ok : checkTreeNode 11 72 15 [1,6,9,11,10,8,4,14,3,2] [13] [] t223827 = true := by
  decide +kernel
def t223826 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223826_ok : checkTreeNode 11 72 15 [1,6,9,11,10,8,4,0,3,2] [14,13] [] t223826 = true := by
  decide +kernel
def t223825 : CertTree := (.advance 0 3 t227443)
theorem t223825_ok : checkTreeNode 11 72 15 [1,6,8,12,10,9,4,0,3,2] [11] [] t223825 = true := by
  dsimp only [t223825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227443_ok]
  decide +kernel
def t223824 : CertTree := (.advance 3 5 t227442)
theorem t223824_ok : checkTreeNode 11 72 15 [1,13,10,7,8,4,0,6,3,2] [] [] t223824 = true := by
  dsimp only [t223824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227442_ok]
  decide +kernel
def t223823 : CertTree := (.branch false t227440 [(6,t227441)])
theorem t223823_ok : checkTreeNode 11 72 15 [1,13,7,10,8,4,0,6,3,2] [] [] t223823 = true := by
  dsimp only [t223823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227440_ok,t227441_ok]
  decide +kernel
def t223822 : CertTree := (.conflictDup 2 5 6 10)
theorem t223822_ok : checkTreeNode 11 72 15 [1,0,7,10,8,4,14,6,3,2] [13] [] t223822 = true := by
  decide +kernel
def t223821 : CertTree := (.conflictDup 0 3 3 6)
theorem t223821_ok : checkTreeNode 11 72 15 [1,14,7,10,8,4,0,6,3,2] [13] [] t223821 = true := by
  decide +kernel
def t223820 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t223820_ok : checkTreeNode 11 72 15 [1,0,7,10,8,4,0,6,3,2] [14,13] [] t223820 = true := by
  decide +kernel
def t223819 : CertTree := (.advance 2 4 t227439)
theorem t223819_ok : checkTreeNode 11 72 15 [1,12,7,8,10,4,0,6,3,2] [] [] t223819 = true := by
  dsimp only [t223819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227439_ok]
  decide +kernel
def t215247 : CertTree := (.conflictDup 0 3 6 10)
theorem t215247_ok : checkTreeNode 11 72 14 [1,6,13,10,9,8,4,11,3,2] [] [] t215247 = true := by
  decide +kernel
def t215246 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215246_ok : checkTreeNode 11 72 14 [1,6,0,10,9,8,4,11,3,2] [13] [] t215246 = true := by
  decide +kernel
def t215245 : CertTree := (.conflictDup 4 6 6 8)
theorem t215245_ok : checkTreeNode 11 72 14 [1,6,0,10,9,8,4,13,3,2] [11] [] t215245 = true := by
  decide +kernel
def t215244 : CertTree := (.conflictDup 1 3 3 5)
theorem t215244_ok : checkTreeNode 11 72 14 [1,6,13,10,9,8,4,0,3,2] [11] [] t215244 = true := by
  decide +kernel
def t215243 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215243_ok : checkTreeNode 11 72 14 [1,6,0,10,9,8,4,0,3,2] [13,11] [] t215243 = true := by
  decide +kernel
def t215242 : CertTree := (.conflictDup 4 6 7 10)
theorem t215242_ok : checkTreeNode 11 72 14 [1,6,0,9,10,8,4,13,3,2] [11] [] t215242 = true := by
  decide +kernel
def t215241 : CertTree := (.conflictDup 2 4 4 7)
theorem t215241_ok : checkTreeNode 11 72 14 [1,6,13,9,10,8,4,0,3,2] [11] [] t215241 = true := by
  decide +kernel
def t215240 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215240_ok : checkTreeNode 11 72 14 [1,6,0,9,10,8,4,0,3,2] [13,11] [] t215240 = true := by
  decide +kernel
def t215239 : CertTree := (.conflictDup 1 3 7 9)
theorem t215239_ok : checkTreeNode 11 72 14 [1,6,10,9,0,8,4,13,3,2] [11] [] t215239 = true := by
  decide +kernel
def t215238 : CertTree := (.conflictDup 1 4 4 7)
theorem t215238_ok : checkTreeNode 11 72 14 [1,6,10,9,13,8,4,0,3,2] [11] [] t215238 = true := by
  decide +kernel
def t215237 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215237_ok : checkTreeNode 11 72 14 [1,6,10,9,0,8,4,0,3,2] [13,11] [] t215237 = true := by
  decide +kernel
def t215236 : CertTree := (.conflictDup 3 5 6 9)
theorem t215236_ok : checkTreeNode 11 72 14 [1,6,0,9,11,8,4,13,3,2] [10] [] t215236 = true := by
  decide +kernel
def t215235 : CertTree := (.conflictDup 1 3 4 6)
theorem t215235_ok : checkTreeNode 11 72 14 [1,6,13,9,11,8,4,0,3,2] [10] [] t215235 = true := by
  decide +kernel
def t215234 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215234_ok : checkTreeNode 11 72 14 [1,6,0,9,11,8,4,0,3,2] [13,10] [] t215234 = true := by
  decide +kernel
def t215233 : CertTree := (.conflictDup 4 6 7 10)
theorem t215233_ok : checkTreeNode 11 72 14 [1,6,9,11,10,8,4,13,3,2] [] [] t215233 = true := by
  decide +kernel
def t215232 : CertTree := (.branch false t223826 [(7,t223827)])
theorem t215232_ok : checkTreeNode 11 72 14 [1,6,9,11,10,8,4,0,3,2] [13] [] t215232 = true := by
  dsimp only [t215232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223826_ok,t223827_ok]
  decide +kernel
def t215231 : CertTree := (.conflictDup 4 6 7 10)
theorem t215231_ok : checkTreeNode 11 72 14 [1,6,9,0,10,8,4,13,3,2] [11] [] t215231 = true := by
  decide +kernel
def t215230 : CertTree := (.conflictDup 2 4 4 7)
theorem t215230_ok : checkTreeNode 11 72 14 [1,6,9,13,10,8,4,0,3,2] [11] [] t215230 = true := by
  decide +kernel
def t215229 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215229_ok : checkTreeNode 11 72 14 [1,6,9,0,10,8,4,0,3,2] [13,11] [] t215229 = true := by
  decide +kernel
def t215228 : CertTree := (.conflictDup 0 3 7 9)
theorem t215228_ok : checkTreeNode 11 72 14 [1,6,9,10,0,8,4,13,3,2] [11] [] t215228 = true := by
  decide +kernel
def t215227 : CertTree := (.conflictDup 1 4 4 7)
theorem t215227_ok : checkTreeNode 11 72 14 [1,6,9,10,13,8,4,0,3,2] [11] [] t215227 = true := by
  decide +kernel
def t215226 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215226_ok : checkTreeNode 11 72 14 [1,6,9,10,0,8,4,0,3,2] [13,11] [] t215226 = true := by
  decide +kernel
def t215225 : CertTree := (.conflictDup 4 6 7 10)
theorem t215225_ok : checkTreeNode 11 72 14 [1,6,9,11,8,10,4,13,3,2] [12] [] t215225 = true := by
  decide +kernel
def t215224 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215224_ok : checkTreeNode 11 72 14 [1,6,9,11,8,10,4,0,3,2] [13,12] [] t215224 = true := by
  decide +kernel
def t215223 : CertTree := (.conflictDup 4 6 7 10)
theorem t215223_ok : checkTreeNode 11 72 14 [1,6,9,12,8,10,4,13,3,2] [11] [] t215223 = true := by
  decide +kernel
def t215222 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215222_ok : checkTreeNode 11 72 14 [1,6,9,12,8,10,4,0,3,2] [13,11] [] t215222 = true := by
  decide +kernel
def t215221 : CertTree := (.conflictDup 0 3 7 9)
theorem t215221_ok : checkTreeNode 11 72 14 [1,6,9,8,11,10,4,13,3,2] [12] [] t215221 = true := by
  decide +kernel
def t215220 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215220_ok : checkTreeNode 11 72 14 [1,6,9,8,11,10,4,0,3,2] [13,12] [] t215220 = true := by
  decide +kernel
def t215219 : CertTree := (.conflictDup 0 3 7 9)
theorem t215219_ok : checkTreeNode 11 72 14 [1,6,9,8,12,10,4,13,3,2] [11] [] t215219 = true := by
  decide +kernel
def t215218 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215218_ok : checkTreeNode 11 72 14 [1,6,9,8,12,10,4,0,3,2] [13,11] [] t215218 = true := by
  decide +kernel
def t215217 : CertTree := (.advance 1 3 t223825)
theorem t215217_ok : checkTreeNode 11 72 14 [1,6,8,12,10,9,4,0,3,2] [11] [] t215217 = true := by
  dsimp only [t215217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223825_ok]
  decide +kernel
def t215216 : CertTree := (.conflictDup 3 6 6 8)
theorem t215216_ok : checkTreeNode 11 72 14 [1,0,10,7,8,4,13,6,3,2] [] [] t215216 = true := by
  decide +kernel
def t215215 : CertTree := (.advance 0 2 t223824)
theorem t215215_ok : checkTreeNode 11 72 14 [1,13,10,7,8,4,0,6,3,2] [] [] t215215 = true := by
  dsimp only [t215215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223824_ok]
  decide +kernel
def t215214 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t215214_ok : checkTreeNode 11 72 14 [1,0,10,7,8,4,0,6,3,2] [13] [] t215214 = true := by
  decide +kernel
def t215213 : CertTree := (.conflictDup 3 6 6 9)
theorem t215213_ok : checkTreeNode 11 72 14 [1,0,7,10,8,4,13,6,3,2] [] [] t215213 = true := by
  decide +kernel
def t215212 : CertTree := (.advance 0 2 t223823)
theorem t215212_ok : checkTreeNode 11 72 14 [1,13,7,10,8,4,0,6,3,2] [] [] t215212 = true := by
  dsimp only [t215212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223823_ok]
  decide +kernel
def t215211 : CertTree := (.branch false t223820 [(1,t223821),(6,t223822)])
theorem t215211_ok : checkTreeNode 11 72 14 [1,0,7,10,8,4,0,6,3,2] [13] [] t215211 = true := by
  dsimp only [t215211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223820_ok,t223821_ok,t223822_ok]
  decide +kernel
def t215210 : CertTree := (.advance 4 6 t223819)
theorem t215210_ok : checkTreeNode 11 72 14 [1,12,7,8,10,4,0,6,3,2] [] [] t215210 = true := by
  dsimp only [t215210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223819_ok]
  decide +kernel
def t197538 : CertTree := (.branch false t215246 [(2,t215247)])
theorem t197538_ok : checkTreeNode 11 72 13 [1,6,0,10,9,8,4,11,3,2] [] [] t197538 = true := by
  dsimp only [t197538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215246_ok,t215247_ok]
  decide +kernel
def t197537 : CertTree := (.branch false t215243 [(2,t215244),(7,t215245)])
theorem t197537_ok : checkTreeNode 11 72 13 [1,6,0,10,9,8,4,0,3,2] [11] [] t197537 = true := by
  dsimp only [t197537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215243_ok,t215244_ok,t215245_ok]
  decide +kernel
def t197536 : CertTree := (.branch false t215240 [(2,t215241),(7,t215242)])
theorem t197536_ok : checkTreeNode 11 72 13 [1,6,0,9,10,8,4,0,3,2] [11] [] t197536 = true := by
  dsimp only [t197536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215240_ok,t215241_ok,t215242_ok]
  decide +kernel
def t197535 : CertTree := (.branch false t215237 [(4,t215238),(7,t215239)])
theorem t197535_ok : checkTreeNode 11 72 13 [1,6,10,9,0,8,4,0,3,2] [11] [] t197535 = true := by
  dsimp only [t197535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215237_ok,t215238_ok,t215239_ok]
  decide +kernel
def t197534 : CertTree := (.branch false t215234 [(2,t215235),(7,t215236)])
theorem t197534_ok : checkTreeNode 11 72 13 [1,6,0,9,11,8,4,0,3,2] [10] [] t197534 = true := by
  dsimp only [t197534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215234_ok,t215235_ok,t215236_ok]
  decide +kernel
def t197533 : CertTree := (.branch false t215232 [(7,t215233)])
theorem t197533_ok : checkTreeNode 11 72 13 [1,6,9,11,10,8,4,0,3,2] [] [] t197533 = true := by
  dsimp only [t197533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215232_ok,t215233_ok]
  decide +kernel
def t197532 : CertTree := (.branch false t215229 [(3,t215230),(7,t215231)])
theorem t197532_ok : checkTreeNode 11 72 13 [1,6,9,0,10,8,4,0,3,2] [11] [] t197532 = true := by
  dsimp only [t197532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215229_ok,t215230_ok,t215231_ok]
  decide +kernel
def t197531 : CertTree := (.branch false t215226 [(4,t215227),(7,t215228)])
theorem t197531_ok : checkTreeNode 11 72 13 [1,6,9,10,0,8,4,0,3,2] [11] [] t197531 = true := by
  dsimp only [t197531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215226_ok,t215227_ok,t215228_ok]
  decide +kernel
def t197530 : CertTree := (.conflictDup 4 6 7 10)
theorem t197530_ok : checkTreeNode 11 72 13 [1,6,0,10,8,9,4,12,3,2] [11] [] t197530 = true := by
  decide +kernel
def t197529 : CertTree := (.conflictDup 1 3 3 5)
theorem t197529_ok : checkTreeNode 11 72 13 [1,6,12,10,8,9,4,0,3,2] [11] [] t197529 = true := by
  decide +kernel
def t197528 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197528_ok : checkTreeNode 11 72 13 [1,6,0,10,8,9,4,0,3,2] [12,11] [] t197528 = true := by
  decide +kernel
def t197527 : CertTree := (.conflictDup 4 6 7 10)
theorem t197527_ok : checkTreeNode 11 72 13 [1,6,0,11,8,9,4,12,3,2] [10] [] t197527 = true := by
  decide +kernel
def t197526 : CertTree := (.conflictDup 0 3 3 5)
theorem t197526_ok : checkTreeNode 11 72 13 [1,6,12,11,8,9,4,0,3,2] [10] [] t197526 = true := by
  decide +kernel
def t197525 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197525_ok : checkTreeNode 11 72 13 [1,6,0,11,8,9,4,0,3,2] [12,10] [] t197525 = true := by
  decide +kernel
def t197524 : CertTree := (.conflictDup 3 5 7 10)
theorem t197524_ok : checkTreeNode 11 72 13 [1,6,0,9,8,10,4,12,3,2] [11] [] t197524 = true := by
  decide +kernel
def t197523 : CertTree := (.conflictDup 1 3 4 6)
theorem t197523_ok : checkTreeNode 11 72 13 [1,6,12,9,8,10,4,0,3,2] [11] [] t197523 = true := by
  decide +kernel
def t197522 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197522_ok : checkTreeNode 11 72 13 [1,6,0,9,8,10,4,0,3,2] [12,11] [] t197522 = true := by
  decide +kernel
def t197521 : CertTree := (.conflictDup 3 5 7 10)
theorem t197521_ok : checkTreeNode 11 72 13 [1,6,0,9,8,11,4,12,3,2] [10] [] t197521 = true := by
  decide +kernel
def t197520 : CertTree := (.conflictDup 0 3 4 6)
theorem t197520_ok : checkTreeNode 11 72 13 [1,6,12,9,8,11,4,0,3,2] [10] [] t197520 = true := by
  decide +kernel
def t197519 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197519_ok : checkTreeNode 11 72 13 [1,6,0,9,8,11,4,0,3,2] [12,10] [] t197519 = true := by
  decide +kernel
def t197518 : CertTree := (.conflictDup 1 3 7 9)
theorem t197518_ok : checkTreeNode 11 72 13 [1,6,9,11,8,10,4,12,3,2] [] [] t197518 = true := by
  decide +kernel
def t197517 : CertTree := (.branch false t215224 [(7,t215225)])
theorem t197517_ok : checkTreeNode 11 72 13 [1,6,9,11,8,10,4,0,3,2] [12] [] t197517 = true := by
  dsimp only [t197517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215224_ok,t215225_ok]
  decide +kernel
def t197516 : CertTree := (.conflictDup 1 3 7 9)
theorem t197516_ok : checkTreeNode 11 72 13 [1,6,9,0,8,10,4,12,3,2] [11] [] t197516 = true := by
  decide +kernel
def t197515 : CertTree := (.branch false t215222 [(7,t215223)])
theorem t197515_ok : checkTreeNode 11 72 13 [1,6,9,12,8,10,4,0,3,2] [11] [] t197515 = true := by
  dsimp only [t197515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215222_ok,t215223_ok]
  decide +kernel
def t197514 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197514_ok : checkTreeNode 11 72 13 [1,6,9,0,8,10,4,0,3,2] [12,11] [] t197514 = true := by
  decide +kernel
def t197513 : CertTree := (.conflictDup 1 3 7 9)
theorem t197513_ok : checkTreeNode 11 72 13 [1,6,9,10,8,0,4,12,3,2] [11] [] t197513 = true := by
  decide +kernel
def t197512 : CertTree := (.conflictDup 0 3 5 7)
theorem t197512_ok : checkTreeNode 11 72 13 [1,6,9,10,8,12,4,0,3,2] [11] [] t197512 = true := by
  decide +kernel
def t197511 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197511_ok : checkTreeNode 11 72 13 [1,6,9,10,8,0,4,0,3,2] [12,11] [] t197511 = true := by
  decide +kernel
def t197510 : CertTree := (.conflictDup 1 3 7 9)
theorem t197510_ok : checkTreeNode 11 72 13 [1,6,9,11,8,0,4,12,3,2] [10] [] t197510 = true := by
  decide +kernel
def t197509 : CertTree := (.conflictDup 0 3 5 7)
theorem t197509_ok : checkTreeNode 11 72 13 [1,6,9,11,8,12,4,0,3,2] [10] [] t197509 = true := by
  decide +kernel
def t197508 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197508_ok : checkTreeNode 11 72 13 [1,6,9,11,8,0,4,0,3,2] [12,10] [] t197508 = true := by
  decide +kernel
def t197507 : CertTree := (.conflictDup 4 6 6 9)
theorem t197507_ok : checkTreeNode 11 72 13 [1,6,0,8,10,9,4,12,3,2] [11] [] t197507 = true := by
  decide +kernel
def t197506 : CertTree := (.conflictDup 0 3 4 6)
theorem t197506_ok : checkTreeNode 11 72 13 [1,6,12,8,10,9,4,0,3,2] [11] [] t197506 = true := by
  decide +kernel
def t197505 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197505_ok : checkTreeNode 11 72 13 [1,6,0,8,10,9,4,0,3,2] [12,11] [] t197505 = true := by
  decide +kernel
def t197504 : CertTree := (.conflictDup 0 3 7 10)
theorem t197504_ok : checkTreeNode 11 72 13 [1,6,10,8,0,9,4,12,3,2] [11] [] t197504 = true := by
  decide +kernel
def t197503 : CertTree := (.conflictDup 0 4 4 7)
theorem t197503_ok : checkTreeNode 11 72 13 [1,6,10,8,12,9,4,0,3,2] [11] [] t197503 = true := by
  decide +kernel
def t197502 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197502_ok : checkTreeNode 11 72 13 [1,6,10,8,0,9,4,0,3,2] [12,11] [] t197502 = true := by
  decide +kernel
def t197501 : CertTree := (.conflictDup 3 5 6 9)
theorem t197501_ok : checkTreeNode 11 72 13 [1,6,0,8,11,9,4,12,3,2] [10] [] t197501 = true := by
  decide +kernel
def t197500 : CertTree := (.conflictDup 2 4 4 6)
theorem t197500_ok : checkTreeNode 11 72 13 [1,6,12,8,11,9,4,0,3,2] [10] [] t197500 = true := by
  decide +kernel
def t197499 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197499_ok : checkTreeNode 11 72 13 [1,6,0,8,11,9,4,0,3,2] [12,10] [] t197499 = true := by
  decide +kernel
def t197498 : CertTree := (.conflictDup 1 3 7 10)
theorem t197498_ok : checkTreeNode 11 72 13 [1,6,11,8,0,9,4,12,3,2] [10] [] t197498 = true := by
  decide +kernel
def t197497 : CertTree := (.conflictDup 1 4 4 7)
theorem t197497_ok : checkTreeNode 11 72 13 [1,6,11,8,12,9,4,0,3,2] [10] [] t197497 = true := by
  decide +kernel
def t197496 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197496_ok : checkTreeNode 11 72 13 [1,6,11,8,0,9,4,0,3,2] [12,10] [] t197496 = true := by
  decide +kernel
def t197495 : CertTree := (.conflictDup 3 5 7 10)
theorem t197495_ok : checkTreeNode 11 72 13 [1,6,0,8,9,10,4,12,3,2] [11] [] t197495 = true := by
  decide +kernel
def t197494 : CertTree := (.conflictDup 0 3 4 6)
theorem t197494_ok : checkTreeNode 11 72 13 [1,6,12,8,9,10,4,0,3,2] [11] [] t197494 = true := by
  decide +kernel
def t197493 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197493_ok : checkTreeNode 11 72 13 [1,6,0,8,9,10,4,0,3,2] [12,11] [] t197493 = true := by
  decide +kernel
def t197492 : CertTree := (.conflictDup 3 5 7 10)
theorem t197492_ok : checkTreeNode 11 72 13 [1,6,0,8,9,11,4,12,3,2] [10] [] t197492 = true := by
  decide +kernel
def t197491 : CertTree := (.conflictDup 2 4 4 6)
theorem t197491_ok : checkTreeNode 11 72 13 [1,6,12,8,9,11,4,0,3,2] [10] [] t197491 = true := by
  decide +kernel
def t197490 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197490_ok : checkTreeNode 11 72 13 [1,6,0,8,9,11,4,0,3,2] [12,10] [] t197490 = true := by
  decide +kernel
def t197489 : CertTree := (.conflictDup 2 4 7 10)
theorem t197489_ok : checkTreeNode 11 72 13 [1,6,9,8,11,10,4,12,3,2] [] [] t197489 = true := by
  decide +kernel
def t197488 : CertTree := (.branch false t215220 [(7,t215221)])
theorem t197488_ok : checkTreeNode 11 72 13 [1,6,9,8,11,10,4,0,3,2] [12] [] t197488 = true := by
  dsimp only [t197488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215220_ok,t215221_ok]
  decide +kernel
def t197487 : CertTree := (.conflictDup 2 4 7 10)
theorem t197487_ok : checkTreeNode 11 72 13 [1,6,9,8,0,10,4,12,3,2] [11] [] t197487 = true := by
  decide +kernel
def t197486 : CertTree := (.branch false t215218 [(7,t215219)])
theorem t197486_ok : checkTreeNode 11 72 13 [1,6,9,8,12,10,4,0,3,2] [11] [] t197486 = true := by
  dsimp only [t197486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215218_ok,t215219_ok]
  decide +kernel
def t197485 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197485_ok : checkTreeNode 11 72 13 [1,6,9,8,0,10,4,0,3,2] [12,11] [] t197485 = true := by
  decide +kernel
def t197484 : CertTree := (.conflictDup 2 4 7 10)
theorem t197484_ok : checkTreeNode 11 72 13 [1,6,9,8,10,0,4,12,3,2] [11] [] t197484 = true := by
  decide +kernel
def t197483 : CertTree := (.conflictDup 0 3 5 7)
theorem t197483_ok : checkTreeNode 11 72 13 [1,6,9,8,10,12,4,0,3,2] [11] [] t197483 = true := by
  decide +kernel
def t197482 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197482_ok : checkTreeNode 11 72 13 [1,6,9,8,10,0,4,0,3,2] [12,11] [] t197482 = true := by
  decide +kernel
def t197481 : CertTree := (.conflictDup 4 6 6 10)
theorem t197481_ok : checkTreeNode 11 72 13 [1,6,0,8,11,10,4,12,3,2] [9] [] t197481 = true := by
  decide +kernel
def t197480 : CertTree := (.conflictDup 0 3 3 5)
theorem t197480_ok : checkTreeNode 11 72 13 [1,6,12,8,11,10,4,0,3,2] [9] [] t197480 = true := by
  decide +kernel
def t197479 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197479_ok : checkTreeNode 11 72 13 [1,6,0,8,11,10,4,0,3,2] [12,9] [] t197479 = true := by
  decide +kernel
def t197478 : CertTree := (.conflictDup 5 7 7 9)
theorem t197478_ok : checkTreeNode 11 72 13 [1,6,0,8,10,11,4,12,3,2] [9] [] t197478 = true := by
  decide +kernel
def t197477 : CertTree := (.conflictDup 1 3 3 5)
theorem t197477_ok : checkTreeNode 11 72 13 [1,6,12,8,10,11,4,0,3,2] [9] [] t197477 = true := by
  decide +kernel
def t197476 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197476_ok : checkTreeNode 11 72 13 [1,6,0,8,10,11,4,0,3,2] [12,9] [] t197476 = true := by
  decide +kernel
def t197475 : CertTree := (.conflictDup 0 3 7 9)
theorem t197475_ok : checkTreeNode 11 72 13 [1,6,8,0,10,9,4,12,3,2] [11] [] t197475 = true := by
  decide +kernel
def t197474 : CertTree := (.advance 5 7 t215217)
theorem t197474_ok : checkTreeNode 11 72 13 [1,6,8,12,10,9,4,0,3,2] [11] [] t197474 = true := by
  dsimp only [t197474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215217_ok]
  decide +kernel
def t197473 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197473_ok : checkTreeNode 11 72 13 [1,6,8,0,10,9,4,0,3,2] [12,11] [] t197473 = true := by
  decide +kernel
def t197472 : CertTree := (.conflictDup 0 3 7 9)
theorem t197472_ok : checkTreeNode 11 72 13 [1,6,8,10,0,9,4,12,3,2] [11] [] t197472 = true := by
  decide +kernel
def t197471 : CertTree := (.conflictDup 0 4 4 7)
theorem t197471_ok : checkTreeNode 11 72 13 [1,6,8,10,12,9,4,0,3,2] [11] [] t197471 = true := by
  decide +kernel
def t197470 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197470_ok : checkTreeNode 11 72 13 [1,6,8,10,0,9,4,0,3,2] [12,11] [] t197470 = true := by
  decide +kernel
def t197469 : CertTree := (.conflictDup 0 3 7 9)
theorem t197469_ok : checkTreeNode 11 72 13 [1,6,8,10,9,0,4,12,3,2] [11] [] t197469 = true := by
  decide +kernel
def t197468 : CertTree := (.conflictDup 0 4 4 7)
theorem t197468_ok : checkTreeNode 11 72 13 [1,6,8,10,9,12,4,0,3,2] [11] [] t197468 = true := by
  decide +kernel
def t197467 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197467_ok : checkTreeNode 11 72 13 [1,6,8,10,9,0,4,0,3,2] [12,11] [] t197467 = true := by
  decide +kernel
def t197466 : CertTree := (.branch false t215214 [(1,t215215),(6,t215216)])
theorem t197466_ok : checkTreeNode 11 72 13 [1,0,10,7,8,4,0,6,3,2] [] [] t197466 = true := by
  dsimp only [t197466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215214_ok,t215215_ok,t215216_ok]
  decide +kernel
def t197465 : CertTree := (.conflictDup 3 5 6 9)
theorem t197465_ok : checkTreeNode 11 72 13 [1,0,8,7,12,4,10,6,3,2] [] [] t197465 = true := by
  decide +kernel
def t197464 : CertTree := (.conflictDup 0 3 6 10)
theorem t197464_ok : checkTreeNode 11 72 13 [1,12,8,7,0,4,10,6,3,2] [] [] t197464 = true := by
  decide +kernel
def t197463 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t197463_ok : checkTreeNode 11 72 13 [1,0,8,7,0,4,10,6,3,2] [12] [] t197463 = true := by
  decide +kernel
def t197462 : CertTree := (.conflictDup 3 6 6 9)
theorem t197462_ok : checkTreeNode 11 72 13 [1,0,8,7,10,4,12,6,3,2] [] [] t197462 = true := by
  decide +kernel
def t197461 : CertTree := (.conflictDup 0 3 3 6)
theorem t197461_ok : checkTreeNode 11 72 13 [1,12,8,7,10,4,0,6,3,2] [] [] t197461 = true := by
  decide +kernel
def t197460 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197460_ok : checkTreeNode 11 72 13 [1,0,8,7,10,4,0,6,3,2] [12] [] t197460 = true := by
  decide +kernel
def t197459 : CertTree := (.branch false t215211 [(1,t215212),(6,t215213)])
theorem t197459_ok : checkTreeNode 11 72 13 [1,0,7,10,8,4,0,6,3,2] [] [] t197459 = true := by
  dsimp only [t197459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215211_ok,t215212_ok,t215213_ok]
  decide +kernel
def t197458 : CertTree := (.conflictDup 4 6 6 8)
theorem t197458_ok : checkTreeNode 11 72 13 [1,0,7,8,12,4,10,6,3,2] [] [] t197458 = true := by
  decide +kernel
def t197457 : CertTree := (.conflictDup 1 3 6 9)
theorem t197457_ok : checkTreeNode 11 72 13 [1,12,7,8,0,4,10,6,3,2] [] [] t197457 = true := by
  decide +kernel
def t197456 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t197456_ok : checkTreeNode 11 72 13 [1,0,7,8,0,4,10,6,3,2] [12] [] t197456 = true := by
  decide +kernel
def t197455 : CertTree := (.conflictDup 3 5 6 8)
theorem t197455_ok : checkTreeNode 11 72 13 [1,0,7,8,10,4,12,6,3,2] [] [] t197455 = true := by
  decide +kernel
def t197454 : CertTree := (.advance 0 2 t215210)
theorem t197454_ok : checkTreeNode 11 72 13 [1,12,7,8,10,4,0,6,3,2] [] [] t197454 = true := by
  dsimp only [t197454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215210_ok]
  decide +kernel
def t197453 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197453_ok : checkTreeNode 11 72 13 [1,0,7,8,10,4,0,6,3,2] [12] [] t197453 = true := by
  decide +kernel
def t169292 : CertTree := (.advance 5 7 t197538)
theorem t169292_ok : checkTreeNode 11 72 12 [1,6,0,10,9,8,4,11,3,2] [] [] t169292 = true := by
  dsimp only [t169292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197538_ok]
  decide +kernel
def t169291 : CertTree := (.conflictDup 2 4 4 7)
theorem t169291_ok : checkTreeNode 11 72 12 [1,6,11,10,9,8,4,0,3,2] [] [] t169291 = true := by
  decide +kernel
def t169290 : CertTree := (.advance 5 7 t197537)
theorem t169290_ok : checkTreeNode 11 72 12 [1,6,0,10,9,8,4,0,3,2] [11] [] t169290 = true := by
  dsimp only [t169290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197537_ok]
  decide +kernel
def t169289 : CertTree := (.conflictDup 4 6 6 10)
theorem t169289_ok : checkTreeNode 11 72 12 [1,6,0,9,11,8,4,10,3,2] [] [] t169289 = true := by
  decide +kernel
def t169288 : CertTree := (.conflictDup 1 3 6 9)
theorem t169288_ok : checkTreeNode 11 72 12 [1,6,11,9,0,8,4,10,3,2] [] [] t169288 = true := by
  decide +kernel
def t169287 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169287_ok : checkTreeNode 11 72 12 [1,6,0,9,0,8,4,10,3,2] [11] [] t169287 = true := by
  decide +kernel
def t169286 : CertTree := (.conflictDup 4 6 6 9)
theorem t169286_ok : checkTreeNode 11 72 12 [1,6,0,9,10,8,4,11,3,2] [] [] t169286 = true := by
  decide +kernel
def t169285 : CertTree := (.conflictDup 0 3 4 6)
theorem t169285_ok : checkTreeNode 11 72 12 [1,6,11,9,10,8,4,0,3,2] [] [] t169285 = true := by
  decide +kernel
def t169284 : CertTree := (.advance 5 7 t197536)
theorem t169284_ok : checkTreeNode 11 72 12 [1,6,0,9,10,8,4,0,3,2] [11] [] t169284 = true := by
  dsimp only [t169284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197536_ok]
  decide +kernel
def t169283 : CertTree := (.conflictDup 1 3 7 10)
theorem t169283_ok : checkTreeNode 11 72 12 [1,6,10,9,0,8,4,11,3,2] [] [] t169283 = true := by
  decide +kernel
def t169282 : CertTree := (.conflictDup 2 4 4 6)
theorem t169282_ok : checkTreeNode 11 72 12 [1,6,10,9,11,8,4,0,3,2] [] [] t169282 = true := by
  decide +kernel
def t169281 : CertTree := (.advance 5 7 t197535)
theorem t169281_ok : checkTreeNode 11 72 12 [1,6,10,9,0,8,4,0,3,2] [11] [] t169281 = true := by
  dsimp only [t169281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197535_ok]
  decide +kernel
def t169280 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169280_ok : checkTreeNode 11 72 12 [1,6,0,9,0,8,4,11,3,2] [10] [] t169280 = true := by
  decide +kernel
def t169279 : CertTree := (.advance 5 7 t197534)
theorem t169279_ok : checkTreeNode 11 72 12 [1,6,0,9,11,8,4,0,3,2] [10] [] t169279 = true := by
  dsimp only [t169279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197534_ok]
  decide +kernel
def t169278 : CertTree := (.dual 8 [(1,p 0x2a520e25061e2948),(4,p 0x294a)] [])
theorem t169278_ok : checkTreeNode 11 72 12 [1,6,11,9,0,8,4,0,3,2] [10] [] t169278 = true := by
  decide +kernel
def t169277 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169277_ok : checkTreeNode 11 72 12 [1,6,0,9,0,8,4,0,3,2] [11,10] [] t169277 = true := by
  decide +kernel
def t169276 : CertTree := (.conflictDup 0 3 7 10)
theorem t169276_ok : checkTreeNode 11 72 12 [1,6,9,0,10,8,4,11,3,2] [] [] t169276 = true := by
  decide +kernel
def t169275 : CertTree := (.advance 5 7 t197533)
theorem t169275_ok : checkTreeNode 11 72 12 [1,6,9,11,10,8,4,0,3,2] [] [] t169275 = true := by
  dsimp only [t169275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197533_ok]
  decide +kernel
def t169274 : CertTree := (.advance 5 7 t197532)
theorem t169274_ok : checkTreeNode 11 72 12 [1,6,9,0,10,8,4,0,3,2] [11] [] t169274 = true := by
  dsimp only [t169274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197532_ok]
  decide +kernel
def t169273 : CertTree := (.conflictDup 0 3 7 10)
theorem t169273_ok : checkTreeNode 11 72 12 [1,6,9,10,0,8,4,11,3,2] [] [] t169273 = true := by
  decide +kernel
def t169272 : CertTree := (.conflictDup 2 4 4 6)
theorem t169272_ok : checkTreeNode 11 72 12 [1,6,9,10,11,8,4,0,3,2] [] [] t169272 = true := by
  decide +kernel
def t169271 : CertTree := (.advance 5 7 t197531)
theorem t169271_ok : checkTreeNode 11 72 12 [1,6,9,10,0,8,4,0,3,2] [11] [] t169271 = true := by
  dsimp only [t169271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197531_ok]
  decide +kernel
def t169270 : CertTree := (.conflictDup 3 5 6 9)
theorem t169270_ok : checkTreeNode 11 72 12 [1,6,0,10,8,9,4,11,3,2] [] [] t169270 = true := by
  decide +kernel
def t169269 : CertTree := (.conflictDup 2 4 4 7)
theorem t169269_ok : checkTreeNode 11 72 12 [1,6,11,10,8,9,4,0,3,2] [] [] t169269 = true := by
  decide +kernel
def t169268 : CertTree := (.branch false t197528 [(2,t197529),(7,t197530)])
theorem t169268_ok : checkTreeNode 11 72 12 [1,6,0,10,8,9,4,0,3,2] [11] [] t169268 = true := by
  dsimp only [t169268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197528_ok,t197529_ok,t197530_ok]
  decide +kernel
def t169267 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169267_ok : checkTreeNode 11 72 12 [1,6,0,0,8,9,4,11,3,2] [10] [] t169267 = true := by
  decide +kernel
def t169266 : CertTree := (.branch false t197525 [(2,t197526),(7,t197527)])
theorem t169266_ok : checkTreeNode 11 72 12 [1,6,0,11,8,9,4,0,3,2] [10] [] t169266 = true := by
  dsimp only [t169266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197525_ok,t197526_ok,t197527_ok]
  decide +kernel
def t169265 : CertTree := (.conflictDup 1 3 4 6)
theorem t169265_ok : checkTreeNode 11 72 12 [1,6,11,0,8,9,4,0,3,2] [10] [] t169265 = true := by
  decide +kernel
def t169264 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t169264_ok : checkTreeNode 11 72 12 [1,6,0,0,8,9,4,0,3,2] [11,10] [] t169264 = true := by
  decide +kernel
def t169263 : CertTree := (.conflictDup 5 7 7 9)
theorem t169263_ok : checkTreeNode 11 72 12 [1,6,0,9,8,10,4,11,3,2] [] [] t169263 = true := by
  decide +kernel
def t169262 : CertTree := (.conflictDup 0 3 4 6)
theorem t169262_ok : checkTreeNode 11 72 12 [1,6,11,9,8,10,4,0,3,2] [] [] t169262 = true := by
  decide +kernel
def t169261 : CertTree := (.branch false t197522 [(2,t197523),(7,t197524)])
theorem t169261_ok : checkTreeNode 11 72 12 [1,6,0,9,8,10,4,0,3,2] [11] [] t169261 = true := by
  dsimp only [t169261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197522_ok,t197523_ok,t197524_ok]
  decide +kernel
def t169260 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t169260_ok : checkTreeNode 11 72 12 [1,6,0,9,8,0,4,11,3,2] [10] [] t169260 = true := by
  decide +kernel
def t169259 : CertTree := (.branch false t197519 [(2,t197520),(7,t197521)])
theorem t169259_ok : checkTreeNode 11 72 12 [1,6,0,9,8,11,4,0,3,2] [10] [] t169259 = true := by
  dsimp only [t169259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197519_ok,t197520_ok,t197521_ok]
  decide +kernel
def t169258 : CertTree := (.conflictDup 1 3 3 5)
theorem t169258_ok : checkTreeNode 11 72 12 [1,6,11,9,8,0,4,0,3,2] [10] [] t169258 = true := by
  decide +kernel
def t169257 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169257_ok : checkTreeNode 11 72 12 [1,6,0,9,8,0,4,0,3,2] [11,10] [] t169257 = true := by
  decide +kernel
def t169256 : CertTree := (.conflictDup 0 3 7 10)
theorem t169256_ok : checkTreeNode 11 72 12 [1,6,9,0,8,10,4,11,3,2] [] [] t169256 = true := by
  decide +kernel
def t169255 : CertTree := (.branch false t197517 [(7,t197518)])
theorem t169255_ok : checkTreeNode 11 72 12 [1,6,9,11,8,10,4,0,3,2] [] [] t169255 = true := by
  dsimp only [t169255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197517_ok,t197518_ok]
  decide +kernel
def t169254 : CertTree := (.branch false t197514 [(3,t197515),(7,t197516)])
theorem t169254_ok : checkTreeNode 11 72 12 [1,6,9,0,8,10,4,0,3,2] [11] [] t169254 = true := by
  dsimp only [t169254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197514_ok,t197515_ok,t197516_ok]
  decide +kernel
def t169253 : CertTree := (.conflictDup 0 3 7 10)
theorem t169253_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,4,11,3,2] [] [] t169253 = true := by
  decide +kernel
def t169252 : CertTree := (.conflictDup 1 3 5 7)
theorem t169252_ok : checkTreeNode 11 72 12 [1,6,9,10,8,11,4,0,3,2] [] [] t169252 = true := by
  decide +kernel
def t169251 : CertTree := (.branch false t197511 [(5,t197512),(7,t197513)])
theorem t169251_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,4,0,3,2] [11] [] t169251 = true := by
  dsimp only [t169251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197511_ok,t197512_ok,t197513_ok]
  decide +kernel
def t169250 : CertTree := (.conflictDup 0 3 7 10)
theorem t169250_ok : checkTreeNode 11 72 12 [1,6,9,0,8,0,4,11,3,2] [10] [] t169250 = true := by
  decide +kernel
def t169249 : CertTree := (.conflictDup 1 3 5 7)
theorem t169249_ok : checkTreeNode 11 72 12 [1,6,9,0,8,11,4,0,3,2] [10] [] t169249 = true := by
  decide +kernel
def t169248 : CertTree := (.branch false t197508 [(5,t197509),(7,t197510)])
theorem t169248_ok : checkTreeNode 11 72 12 [1,6,9,11,8,0,4,0,3,2] [10] [] t169248 = true := by
  dsimp only [t169248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197508_ok,t197509_ok,t197510_ok]
  decide +kernel
def t169247 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169247_ok : checkTreeNode 11 72 12 [1,6,9,0,8,0,4,0,3,2] [11,10] [] t169247 = true := by
  decide +kernel
def t169246 : CertTree := (.conflictDup 3 5 6 9)
theorem t169246_ok : checkTreeNode 11 72 12 [1,6,0,8,10,9,4,11,3,2] [] [] t169246 = true := by
  decide +kernel
def t169245 : CertTree := (.conflictDup 2 4 4 6)
theorem t169245_ok : checkTreeNode 11 72 12 [1,6,11,8,10,9,4,0,3,2] [] [] t169245 = true := by
  decide +kernel
def t169244 : CertTree := (.branch false t197505 [(2,t197506),(7,t197507)])
theorem t169244_ok : checkTreeNode 11 72 12 [1,6,0,8,10,9,4,0,3,2] [11] [] t169244 = true := by
  dsimp only [t169244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197505_ok,t197506_ok,t197507_ok]
  decide +kernel
def t169243 : CertTree := (.conflictDup 1 3 7 10)
theorem t169243_ok : checkTreeNode 11 72 12 [1,6,10,8,0,9,4,11,3,2] [] [] t169243 = true := by
  decide +kernel
def t169242 : CertTree := (.conflictDup 1 4 4 7)
theorem t169242_ok : checkTreeNode 11 72 12 [1,6,10,8,11,9,4,0,3,2] [] [] t169242 = true := by
  decide +kernel
def t169241 : CertTree := (.branch false t197502 [(4,t197503),(7,t197504)])
theorem t169241_ok : checkTreeNode 11 72 12 [1,6,10,8,0,9,4,0,3,2] [11] [] t169241 = true := by
  dsimp only [t169241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197502_ok,t197503_ok,t197504_ok]
  decide +kernel
def t169240 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t169240_ok : checkTreeNode 11 72 12 [1,6,0,8,0,9,4,11,3,2] [10] [] t169240 = true := by
  decide +kernel
def t169239 : CertTree := (.branch false t197499 [(2,t197500),(7,t197501)])
theorem t169239_ok : checkTreeNode 11 72 12 [1,6,0,8,11,9,4,0,3,2] [10] [] t169239 = true := by
  dsimp only [t169239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197499_ok,t197500_ok,t197501_ok]
  decide +kernel
def t169238 : CertTree := (.branch false t197496 [(4,t197497),(7,t197498)])
theorem t169238_ok : checkTreeNode 11 72 12 [1,6,11,8,0,9,4,0,3,2] [10] [] t169238 = true := by
  dsimp only [t169238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197496_ok,t197497_ok,t197498_ok]
  decide +kernel
def t169237 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169237_ok : checkTreeNode 11 72 12 [1,6,0,8,0,9,4,0,3,2] [11,10] [] t169237 = true := by
  decide +kernel
def t169236 : CertTree := (.conflictDup 5 7 7 9)
theorem t169236_ok : checkTreeNode 11 72 12 [1,6,0,8,9,10,4,11,3,2] [] [] t169236 = true := by
  decide +kernel
def t169235 : CertTree := (.conflictDup 2 4 4 6)
theorem t169235_ok : checkTreeNode 11 72 12 [1,6,11,8,9,10,4,0,3,2] [] [] t169235 = true := by
  decide +kernel
def t169234 : CertTree := (.branch false t197493 [(2,t197494),(7,t197495)])
theorem t169234_ok : checkTreeNode 11 72 12 [1,6,0,8,9,10,4,0,3,2] [11] [] t169234 = true := by
  dsimp only [t169234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197493_ok,t197494_ok,t197495_ok]
  decide +kernel
def t169233 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t169233_ok : checkTreeNode 11 72 12 [1,6,0,8,9,0,4,11,3,2] [10] [] t169233 = true := by
  decide +kernel
def t169232 : CertTree := (.branch false t197490 [(2,t197491),(7,t197492)])
theorem t169232_ok : checkTreeNode 11 72 12 [1,6,0,8,9,11,4,0,3,2] [10] [] t169232 = true := by
  dsimp only [t169232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197490_ok,t197491_ok,t197492_ok]
  decide +kernel
def t169231 : CertTree := (.conflictDup 1 3 3 5)
theorem t169231_ok : checkTreeNode 11 72 12 [1,6,11,8,9,0,4,0,3,2] [10] [] t169231 = true := by
  decide +kernel
def t169230 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169230_ok : checkTreeNode 11 72 12 [1,6,0,8,9,0,4,0,3,2] [11,10] [] t169230 = true := by
  decide +kernel
def t169229 : CertTree := (.conflictDup 0 3 7 10)
theorem t169229_ok : checkTreeNode 11 72 12 [1,6,9,8,0,10,4,11,3,2] [] [] t169229 = true := by
  decide +kernel
def t169228 : CertTree := (.branch false t197488 [(7,t197489)])
theorem t169228_ok : checkTreeNode 11 72 12 [1,6,9,8,11,10,4,0,3,2] [] [] t169228 = true := by
  dsimp only [t169228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197488_ok,t197489_ok]
  decide +kernel
def t169227 : CertTree := (.branch false t197485 [(4,t197486),(7,t197487)])
theorem t169227_ok : checkTreeNode 11 72 12 [1,6,9,8,0,10,4,0,3,2] [11] [] t169227 = true := by
  dsimp only [t169227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197485_ok,t197486_ok,t197487_ok]
  decide +kernel
def t169226 : CertTree := (.conflictDup 0 3 7 10)
theorem t169226_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,4,11,3,2] [] [] t169226 = true := by
  decide +kernel
def t169225 : CertTree := (.conflictDup 1 3 5 7)
theorem t169225_ok : checkTreeNode 11 72 12 [1,6,9,8,10,11,4,0,3,2] [] [] t169225 = true := by
  decide +kernel
def t169224 : CertTree := (.branch false t197482 [(5,t197483),(7,t197484)])
theorem t169224_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,4,0,3,2] [11] [] t169224 = true := by
  dsimp only [t169224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197482_ok,t197483_ok,t197484_ok]
  decide +kernel
def t169223 : CertTree := (.conflictDup 5 7 7 9)
theorem t169223_ok : checkTreeNode 11 72 12 [1,6,0,8,0,10,4,11,3,2] [9] [] t169223 = true := by
  decide +kernel
def t169222 : CertTree := (.branch false t197479 [(2,t197480),(7,t197481)])
theorem t169222_ok : checkTreeNode 11 72 12 [1,6,0,8,11,10,4,0,3,2] [9] [] t169222 = true := by
  dsimp only [t169222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197479_ok,t197480_ok,t197481_ok]
  decide +kernel
def t169221 : CertTree := (.dual 6 [(1,p 0x1529071e2948)] [])
theorem t169221_ok : checkTreeNode 11 72 12 [1,6,11,8,0,10,4,0,3,2] [9] [] t169221 = true := by
  decide +kernel
def t169220 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169220_ok : checkTreeNode 11 72 12 [1,6,0,8,0,10,4,0,3,2] [11,9] [] t169220 = true := by
  decide +kernel
def t169219 : CertTree := (.conflictDup 3 5 6 9)
theorem t169219_ok : checkTreeNode 11 72 12 [1,6,0,8,10,0,4,11,3,2] [9] [] t169219 = true := by
  decide +kernel
def t169218 : CertTree := (.branch false t197476 [(2,t197477),(7,t197478)])
theorem t169218_ok : checkTreeNode 11 72 12 [1,6,0,8,10,11,4,0,3,2] [9] [] t169218 = true := by
  dsimp only [t169218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197476_ok,t197477_ok,t197478_ok]
  decide +kernel
def t169217 : CertTree := (.conflictDup 0 3 3 5)
theorem t169217_ok : checkTreeNode 11 72 12 [1,6,11,8,10,0,4,0,3,2] [9] [] t169217 = true := by
  decide +kernel
def t169216 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169216_ok : checkTreeNode 11 72 12 [1,6,0,8,10,0,4,0,3,2] [11,9] [] t169216 = true := by
  decide +kernel
def t169215 : CertTree := (.conflictDup 1 3 7 9)
theorem t169215_ok : checkTreeNode 11 72 12 [1,6,8,0,10,9,4,11,3,2] [] [] t169215 = true := by
  decide +kernel
def t169214 : CertTree := (.conflictDup 2 4 4 6)
theorem t169214_ok : checkTreeNode 11 72 12 [1,6,8,11,10,9,4,0,3,2] [] [] t169214 = true := by
  decide +kernel
def t169213 : CertTree := (.branch false t197473 [(3,t197474),(7,t197475)])
theorem t169213_ok : checkTreeNode 11 72 12 [1,6,8,0,10,9,4,0,3,2] [11] [] t169213 = true := by
  dsimp only [t169213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197473_ok,t197474_ok,t197475_ok]
  decide +kernel
def t169212 : CertTree := (.conflictDup 1 3 7 9)
theorem t169212_ok : checkTreeNode 11 72 12 [1,6,8,10,0,9,4,11,3,2] [] [] t169212 = true := by
  decide +kernel
def t169211 : CertTree := (.conflictDup 1 4 4 7)
theorem t169211_ok : checkTreeNode 11 72 12 [1,6,8,10,11,9,4,0,3,2] [] [] t169211 = true := by
  decide +kernel
def t169210 : CertTree := (.branch false t197470 [(4,t197471),(7,t197472)])
theorem t169210_ok : checkTreeNode 11 72 12 [1,6,8,10,0,9,4,0,3,2] [11] [] t169210 = true := by
  dsimp only [t169210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197470_ok,t197471_ok,t197472_ok]
  decide +kernel
def t169209 : CertTree := (.conflictDup 1 3 7 9)
theorem t169209_ok : checkTreeNode 11 72 12 [1,6,8,10,9,0,4,11,3,2] [] [] t169209 = true := by
  decide +kernel
def t169208 : CertTree := (.conflictDup 0 3 5 7)
theorem t169208_ok : checkTreeNode 11 72 12 [1,6,8,10,9,11,4,0,3,2] [] [] t169208 = true := by
  decide +kernel
def t169207 : CertTree := (.branch false t197467 [(5,t197468),(7,t197469)])
theorem t169207_ok : checkTreeNode 11 72 12 [1,6,8,10,9,0,4,0,3,2] [11] [] t169207 = true := by
  dsimp only [t169207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197467_ok,t197468_ok,t197469_ok]
  decide +kernel
def t169206 : CertTree := (.conflictDup 1 3 7 9)
theorem t169206_ok : checkTreeNode 11 72 12 [1,6,8,0,9,0,4,11,3,2] [10] [] t169206 = true := by
  decide +kernel
def t169205 : CertTree := (.conflictDup 0 3 5 7)
theorem t169205_ok : checkTreeNode 11 72 12 [1,6,8,0,9,11,4,0,3,2] [10] [] t169205 = true := by
  decide +kernel
def t169204 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t169204_ok : checkTreeNode 11 72 12 [1,6,8,11,9,0,4,0,3,2] [10] [] t169204 = true := by
  decide +kernel
def t169203 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169203_ok : checkTreeNode 11 72 12 [1,6,8,0,9,0,4,0,3,2] [11,10] [] t169203 = true := by
  decide +kernel
def t169202 : CertTree := (.conflictDup 1 3 7 9)
theorem t169202_ok : checkTreeNode 11 72 12 [1,6,8,9,10,0,4,11,3,2] [] [] t169202 = true := by
  decide +kernel
def t169201 : CertTree := (.conflictDup 0 3 5 7)
theorem t169201_ok : checkTreeNode 11 72 12 [1,6,8,9,10,11,4,0,3,2] [] [] t169201 = true := by
  decide +kernel
def t169200 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t169200_ok : checkTreeNode 11 72 12 [1,6,8,9,10,0,4,0,3,2] [11] [] t169200 = true := by
  decide +kernel
def t169199 : CertTree := (.advance 4 6 t197466)
theorem t169199_ok : checkTreeNode 11 72 12 [1,0,10,7,8,4,0,6,3,2] [] [] t169199 = true := by
  dsimp only [t169199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197466_ok]
  decide +kernel
def t169198 : CertTree := (.branch false t197463 [(1,t197464),(4,t197465)])
theorem t169198_ok : checkTreeNode 11 72 12 [1,0,8,7,0,4,10,6,3,2] [] [] t169198 = true := by
  dsimp only [t169198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197463_ok,t197464_ok,t197465_ok]
  decide +kernel
def t169197 : CertTree := (.branch false t197460 [(1,t197461),(6,t197462)])
theorem t169197_ok : checkTreeNode 11 72 12 [1,0,8,7,10,4,0,6,3,2] [] [] t169197 = true := by
  dsimp only [t169197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197460_ok,t197461_ok,t197462_ok]
  decide +kernel
def t169196 : CertTree := (.advance 4 6 t197459)
theorem t169196_ok : checkTreeNode 11 72 12 [1,0,7,10,8,4,0,6,3,2] [] [] t169196 = true := by
  dsimp only [t169196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197459_ok]
  decide +kernel
def t169195 : CertTree := (.branch false t197456 [(1,t197457),(4,t197458)])
theorem t169195_ok : checkTreeNode 11 72 12 [1,0,7,8,0,4,10,6,3,2] [] [] t169195 = true := by
  dsimp only [t169195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197456_ok,t197457_ok,t197458_ok]
  decide +kernel
def t169194 : CertTree := (.branch false t197453 [(1,t197454),(6,t197455)])
theorem t169194_ok : checkTreeNode 11 72 12 [1,0,7,8,10,4,0,6,3,2] [] [] t169194 = true := by
  dsimp only [t169194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197453_ok,t197454_ok,t197455_ok]
  decide +kernel
def t132543 : CertTree := (.conflictDup 4 6 6 9)
theorem t132543_ok : checkTreeNode 11 72 11 [1,6,0,0,9,8,4,10,3,2] [] [] t132543 = true := by
  decide +kernel
def t132542 : CertTree := (.branch false t169290 [(2,t169291),(7,t169292)])
theorem t132542_ok : checkTreeNode 11 72 11 [1,6,0,10,9,8,4,0,3,2] [] [] t132542 = true := by
  dsimp only [t132542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169290_ok,t169291_ok,t169292_ok]
  decide +kernel
def t132541 : CertTree := (.conflictDup 0 3 4 6)
theorem t132541_ok : checkTreeNode 11 72 11 [1,6,10,0,9,8,4,0,3,2] [] [] t132541 = true := by
  decide +kernel
def t132540 : CertTree := (.dual 10002 [(1667,p 0xa94838b24318818c2),(3333,p 0x1218c6)] [])
theorem t132540_ok : checkTreeNode 11 72 11 [1,6,0,0,9,8,4,0,3,2] [10] [] t132540 = true := by
  decide +kernel
def t132539 : CertTree := (.branch false t169287 [(2,t169288),(4,t169289)])
theorem t132539_ok : checkTreeNode 11 72 11 [1,6,0,9,0,8,4,10,3,2] [] [] t132539 = true := by
  dsimp only [t132539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169287_ok,t169288_ok,t169289_ok]
  decide +kernel
def t132538 : CertTree := (.branch false t169284 [(2,t169285),(7,t169286)])
theorem t132538_ok : checkTreeNode 11 72 11 [1,6,0,9,10,8,4,0,3,2] [] [] t132538 = true := by
  dsimp only [t132538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169284_ok,t169285_ok,t169286_ok]
  decide +kernel
def t132537 : CertTree := (.branch false t169281 [(4,t169282),(7,t169283)])
theorem t132537_ok : checkTreeNode 11 72 11 [1,6,10,9,0,8,4,0,3,2] [] [] t132537 = true := by
  dsimp only [t132537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169281_ok,t169282_ok,t169283_ok]
  decide +kernel
def t132536 : CertTree := (.branch false t169277 [(2,t169278),(4,t169279),(7,t169280)])
theorem t132536_ok : checkTreeNode 11 72 11 [1,6,0,9,0,8,4,0,3,2] [10] [] t132536 = true := by
  dsimp only [t132536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169277_ok,t169278_ok,t169279_ok,t169280_ok]
  decide +kernel
def t132535 : CertTree := (.conflictDup 1 3 7 10)
theorem t132535_ok : checkTreeNode 11 72 11 [1,6,9,0,0,8,4,10,3,2] [] [] t132535 = true := by
  decide +kernel
def t132534 : CertTree := (.branch false t169274 [(3,t169275),(7,t169276)])
theorem t132534_ok : checkTreeNode 11 72 11 [1,6,9,0,10,8,4,0,3,2] [] [] t132534 = true := by
  dsimp only [t132534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169274_ok,t169275_ok,t169276_ok]
  decide +kernel
def t132533 : CertTree := (.branch false t169271 [(4,t169272),(7,t169273)])
theorem t132533_ok : checkTreeNode 11 72 11 [1,6,9,10,0,8,4,0,3,2] [] [] t132533 = true := by
  dsimp only [t132533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169271_ok,t169272_ok,t169273_ok]
  decide +kernel
def t132532 : CertTree := (.dual 10002 [(1667,p 0x54a41c6922106),(6666,p 0x162108)] [])
theorem t132532_ok : checkTreeNode 11 72 11 [1,6,9,0,0,8,4,0,3,2] [10] [] t132532 = true := by
  decide +kernel
def t132531 : CertTree := (.conflictDup 5 7 7 10)
theorem t132531_ok : checkTreeNode 11 72 11 [1,6,0,0,8,10,4,9,3,2] [] [] t132531 = true := by
  decide +kernel
def t132530 : CertTree := (.conflictDup 3 5 6 10)
theorem t132530_ok : checkTreeNode 11 72 11 [1,6,0,10,8,0,4,9,3,2] [] [] t132530 = true := by
  decide +kernel
def t132529 : CertTree := (.conflictDup 1 3 6 9)
theorem t132529_ok : checkTreeNode 11 72 11 [1,6,10,0,8,0,4,9,3,2] [] [] t132529 = true := by
  decide +kernel
def t132528 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132528_ok : checkTreeNode 11 72 11 [1,6,0,0,8,0,4,9,3,2] [10] [] t132528 = true := by
  decide +kernel
def t132527 : CertTree := (.conflictDup 5 7 7 9)
theorem t132527_ok : checkTreeNode 11 72 11 [1,6,0,0,8,9,4,10,3,2] [] [] t132527 = true := by
  decide +kernel
def t132526 : CertTree := (.branch false t169268 [(2,t169269),(7,t169270)])
theorem t132526_ok : checkTreeNode 11 72 11 [1,6,0,10,8,9,4,0,3,2] [] [] t132526 = true := by
  dsimp only [t132526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169268_ok,t169269_ok,t169270_ok]
  decide +kernel
def t132525 : CertTree := (.conflictDup 0 3 4 6)
theorem t132525_ok : checkTreeNode 11 72 11 [1,6,10,0,8,9,4,0,3,2] [] [] t132525 = true := by
  decide +kernel
def t132524 : CertTree := (.branch false t169264 [(2,t169265),(3,t169266),(7,t169267)])
theorem t132524_ok : checkTreeNode 11 72 11 [1,6,0,0,8,9,4,0,3,2] [10] [] t132524 = true := by
  dsimp only [t132524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169264_ok,t169265_ok,t169266_ok,t169267_ok]
  decide +kernel
def t132523 : CertTree := (.conflictDup 3 5 6 9)
theorem t132523_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,4,10,3,2] [] [] t132523 = true := by
  decide +kernel
def t132522 : CertTree := (.branch false t169261 [(2,t169262),(7,t169263)])
theorem t132522_ok : checkTreeNode 11 72 11 [1,6,0,9,8,10,4,0,3,2] [] [] t132522 = true := by
  dsimp only [t132522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169261_ok,t169262_ok,t169263_ok]
  decide +kernel
def t132521 : CertTree := (.conflictDup 0 3 3 5)
theorem t132521_ok : checkTreeNode 11 72 11 [1,6,10,9,8,0,4,0,3,2] [] [] t132521 = true := by
  decide +kernel
def t132520 : CertTree := (.branch false t169257 [(2,t169258),(5,t169259),(7,t169260)])
theorem t132520_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,4,0,3,2] [10] [] t132520 = true := by
  dsimp only [t132520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169257_ok,t169258_ok,t169259_ok,t169260_ok]
  decide +kernel
def t132519 : CertTree := (.conflictDup 1 3 7 10)
theorem t132519_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,4,10,3,2] [] [] t132519 = true := by
  decide +kernel
def t132518 : CertTree := (.branch false t169254 [(3,t169255),(7,t169256)])
theorem t132518_ok : checkTreeNode 11 72 11 [1,6,9,0,8,10,4,0,3,2] [] [] t132518 = true := by
  dsimp only [t132518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169254_ok,t169255_ok,t169256_ok]
  decide +kernel
def t132517 : CertTree := (.branch false t169251 [(5,t169252),(7,t169253)])
theorem t132517_ok : checkTreeNode 11 72 11 [1,6,9,10,8,0,4,0,3,2] [] [] t132517 = true := by
  dsimp only [t132517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169251_ok,t169252_ok,t169253_ok]
  decide +kernel
def t132516 : CertTree := (.branch false t169247 [(3,t169248),(5,t169249),(7,t169250)])
theorem t132516_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,4,0,3,2] [10] [] t132516 = true := by
  dsimp only [t132516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169247_ok,t169248_ok,t169249_ok,t169250_ok]
  decide +kernel
def t132515 : CertTree := (.conflictDup 5 7 7 10)
theorem t132515_ok : checkTreeNode 11 72 11 [1,6,0,8,0,10,4,9,3,2] [] [] t132515 = true := by
  decide +kernel
def t132514 : CertTree := (.conflictDup 3 5 6 10)
theorem t132514_ok : checkTreeNode 11 72 11 [1,6,0,8,10,0,4,9,3,2] [] [] t132514 = true := by
  decide +kernel
def t132513 : CertTree := (.conflictDup 2 4 6 10)
theorem t132513_ok : checkTreeNode 11 72 11 [1,6,10,8,0,0,4,9,3,2] [] [] t132513 = true := by
  decide +kernel
def t132512 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t132512_ok : checkTreeNode 11 72 11 [1,6,0,8,0,0,4,9,3,2] [10] [] t132512 = true := by
  decide +kernel
def t132511 : CertTree := (.conflictDup 5 7 7 9)
theorem t132511_ok : checkTreeNode 11 72 11 [1,6,0,8,0,9,4,10,3,2] [] [] t132511 = true := by
  decide +kernel
def t132510 : CertTree := (.branch false t169244 [(2,t169245),(7,t169246)])
theorem t132510_ok : checkTreeNode 11 72 11 [1,6,0,8,10,9,4,0,3,2] [] [] t132510 = true := by
  dsimp only [t132510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169244_ok,t169245_ok,t169246_ok]
  decide +kernel
def t132509 : CertTree := (.branch false t169241 [(4,t169242),(7,t169243)])
theorem t132509_ok : checkTreeNode 11 72 11 [1,6,10,8,0,9,4,0,3,2] [] [] t132509 = true := by
  dsimp only [t132509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169241_ok,t169242_ok,t169243_ok]
  decide +kernel
def t132508 : CertTree := (.branch false t169237 [(2,t169238),(4,t169239),(7,t169240)])
theorem t132508_ok : checkTreeNode 11 72 11 [1,6,0,8,0,9,4,0,3,2] [10] [] t132508 = true := by
  dsimp only [t132508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169237_ok,t169238_ok,t169239_ok,t169240_ok]
  decide +kernel
def t132507 : CertTree := (.conflictDup 3 5 6 9)
theorem t132507_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,4,10,3,2] [] [] t132507 = true := by
  decide +kernel
def t132506 : CertTree := (.branch false t169234 [(2,t169235),(7,t169236)])
theorem t132506_ok : checkTreeNode 11 72 11 [1,6,0,8,9,10,4,0,3,2] [] [] t132506 = true := by
  dsimp only [t132506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169234_ok,t169235_ok,t169236_ok]
  decide +kernel
def t132505 : CertTree := (.conflictDup 0 3 3 5)
theorem t132505_ok : checkTreeNode 11 72 11 [1,6,10,8,9,0,4,0,3,2] [] [] t132505 = true := by
  decide +kernel
def t132504 : CertTree := (.branch false t169230 [(2,t169231),(5,t169232),(7,t169233)])
theorem t132504_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,4,0,3,2] [10] [] t132504 = true := by
  dsimp only [t132504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169230_ok,t169231_ok,t169232_ok,t169233_ok]
  decide +kernel
def t132503 : CertTree := (.conflictDup 1 3 7 10)
theorem t132503_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,4,10,3,2] [] [] t132503 = true := by
  decide +kernel
def t132502 : CertTree := (.branch false t169227 [(4,t169228),(7,t169229)])
theorem t132502_ok : checkTreeNode 11 72 11 [1,6,9,8,0,10,4,0,3,2] [] [] t132502 = true := by
  dsimp only [t132502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169227_ok,t169228_ok,t169229_ok]
  decide +kernel
def t132501 : CertTree := (.branch false t169224 [(5,t169225),(7,t169226)])
theorem t132501_ok : checkTreeNode 11 72 11 [1,6,9,8,10,0,4,0,3,2] [] [] t132501 = true := by
  dsimp only [t132501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169224_ok,t169225_ok,t169226_ok]
  decide +kernel
def t132500 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e2948),(3333,p 0x1a294a)] [])
theorem t132500_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,4,0,3,2] [10] [] t132500 = true := by
  decide +kernel
def t132499 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t132499_ok : checkTreeNode 11 72 11 [1,6,0,8,0,0,4,10,3,2] [9] [] t132499 = true := by
  decide +kernel
def t132498 : CertTree := (.branch false t169220 [(2,t169221),(4,t169222),(7,t169223)])
theorem t132498_ok : checkTreeNode 11 72 11 [1,6,0,8,0,10,4,0,3,2] [9] [] t132498 = true := by
  dsimp only [t132498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169220_ok,t169221_ok,t169222_ok,t169223_ok]
  decide +kernel
def t132497 : CertTree := (.branch false t169216 [(2,t169217),(5,t169218),(7,t169219)])
theorem t132497_ok : checkTreeNode 11 72 11 [1,6,0,8,10,0,4,0,3,2] [9] [] t132497 = true := by
  dsimp only [t132497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169216_ok,t169217_ok,t169218_ok,t169219_ok]
  decide +kernel
def t132496 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e2948),(3333,p 0x1a294a)] [])
theorem t132496_ok : checkTreeNode 11 72 11 [1,6,10,8,0,0,4,0,3,2] [9] [] t132496 = true := by
  decide +kernel
def t132495 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132495_ok : checkTreeNode 11 72 11 [1,6,0,8,0,0,4,0,3,2] [10,9] [] t132495 = true := by
  decide +kernel
def t132494 : CertTree := (.conflictDup 0 3 7 10)
theorem t132494_ok : checkTreeNode 11 72 11 [1,6,8,0,0,9,4,10,3,2] [] [] t132494 = true := by
  decide +kernel
def t132493 : CertTree := (.branch false t169213 [(3,t169214),(7,t169215)])
theorem t132493_ok : checkTreeNode 11 72 11 [1,6,8,0,10,9,4,0,3,2] [] [] t132493 = true := by
  dsimp only [t132493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169213_ok,t169214_ok,t169215_ok]
  decide +kernel
def t132492 : CertTree := (.branch false t169210 [(4,t169211),(7,t169212)])
theorem t132492_ok : checkTreeNode 11 72 11 [1,6,8,10,0,9,4,0,3,2] [] [] t132492 = true := by
  dsimp only [t132492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169210_ok,t169211_ok,t169212_ok]
  decide +kernel
def t132491 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t132491_ok : checkTreeNode 11 72 11 [1,6,8,0,0,9,4,0,3,2] [10] [] t132491 = true := by
  decide +kernel
def t132490 : CertTree := (.conflictDup 0 3 7 10)
theorem t132490_ok : checkTreeNode 11 72 11 [1,6,8,0,9,0,4,10,3,2] [] [] t132490 = true := by
  decide +kernel
def t132489 : CertTree := (.conflictDup 1 3 5 7)
theorem t132489_ok : checkTreeNode 11 72 11 [1,6,8,0,9,10,4,0,3,2] [] [] t132489 = true := by
  decide +kernel
def t132488 : CertTree := (.branch false t169207 [(5,t169208),(7,t169209)])
theorem t132488_ok : checkTreeNode 11 72 11 [1,6,8,10,9,0,4,0,3,2] [] [] t132488 = true := by
  dsimp only [t132488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169207_ok,t169208_ok,t169209_ok]
  decide +kernel
def t132487 : CertTree := (.branch false t169203 [(3,t169204),(5,t169205),(7,t169206)])
theorem t132487_ok : checkTreeNode 11 72 11 [1,6,8,0,9,0,4,0,3,2] [10] [] t132487 = true := by
  dsimp only [t132487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169203_ok,t169204_ok,t169205_ok,t169206_ok]
  decide +kernel
def t132486 : CertTree := (.conflictDup 0 3 7 10)
theorem t132486_ok : checkTreeNode 11 72 11 [1,6,8,9,0,0,4,10,3,2] [] [] t132486 = true := by
  decide +kernel
def t132485 : CertTree := (.conflictDup 1 3 5 7)
theorem t132485_ok : checkTreeNode 11 72 11 [1,6,8,9,0,10,4,0,3,2] [] [] t132485 = true := by
  decide +kernel
def t132484 : CertTree := (.branch false t169200 [(5,t169201),(7,t169202)])
theorem t132484_ok : checkTreeNode 11 72 11 [1,6,8,9,10,0,4,0,3,2] [] [] t132484 = true := by
  dsimp only [t132484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169200_ok,t169201_ok,t169202_ok]
  decide +kernel
def t132483 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e2948),(3333,p 0x1a294a)] [])
theorem t132483_ok : checkTreeNode 11 72 11 [1,6,8,9,0,0,4,0,3,2] [10] [] t132483 = true := by
  decide +kernel
def t132482 : CertTree := (.conflictDup 3 6 6 9)
theorem t132482_ok : checkTreeNode 11 72 11 [1,0,0,7,8,4,10,6,3,2] [] [] t132482 = true := by
  decide +kernel
def t132481 : CertTree := (.advance 7 10 t169199)
theorem t132481_ok : checkTreeNode 11 72 11 [1,0,10,7,8,4,0,6,3,2] [] [] t132481 = true := by
  dsimp only [t132481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169199_ok]
  decide +kernel
def t132480 : CertTree := (.conflictDup 0 2 7 10)
theorem t132480_ok : checkTreeNode 11 72 11 [1,10,0,7,8,4,0,6,3,2] [] [] t132480 = true := by
  decide +kernel
def t132479 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t132479_ok : checkTreeNode 11 72 11 [1,0,0,7,8,4,0,6,3,2] [10] [] t132479 = true := by
  decide +kernel
def t132478 : CertTree := (.advance 7 10 t169198)
theorem t132478_ok : checkTreeNode 11 72 11 [1,0,8,7,0,4,10,6,3,2] [] [] t132478 = true := by
  dsimp only [t132478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169198_ok]
  decide +kernel
def t132477 : CertTree := (.advance 7 10 t169197)
theorem t132477_ok : checkTreeNode 11 72 11 [1,0,8,7,10,4,0,6,3,2] [] [] t132477 = true := by
  dsimp only [t132477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169197_ok]
  decide +kernel
def t132476 : CertTree := (.conflictDup 0 2 7 10)
theorem t132476_ok : checkTreeNode 11 72 11 [1,10,8,7,0,4,0,6,3,2] [] [] t132476 = true := by
  decide +kernel
def t132475 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t132475_ok : checkTreeNode 11 72 11 [1,0,8,7,0,4,0,6,3,2] [10] [] t132475 = true := by
  decide +kernel
def t132474 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t132474_ok : checkTreeNode 11 72 11 [1,0,7,0,8,4,10,6,3,2] [] [] t132474 = true := by
  decide +kernel
def t132473 : CertTree := (.advance 7 10 t169196)
theorem t132473_ok : checkTreeNode 11 72 11 [1,0,7,10,8,4,0,6,3,2] [] [] t132473 = true := by
  dsimp only [t132473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169196_ok]
  decide +kernel
def t132472 : CertTree := (.conflictDup 0 2 7 10)
theorem t132472_ok : checkTreeNode 11 72 11 [1,10,7,0,8,4,0,6,3,2] [] [] t132472 = true := by
  decide +kernel
def t132471 : CertTree := (.dual 10004 [(385,p 0x1528e614728f1883162882),(769,p 0x111ce60e728d14830e1882),(1923,p 0x39ce10840a1082)] [])
theorem t132471_ok : checkTreeNode 11 72 11 [1,0,7,0,8,4,0,6,3,2] [10] [] t132471 = true := by
  decide +kernel
def t132470 : CertTree := (.advance 7 10 t169195)
theorem t132470_ok : checkTreeNode 11 72 11 [1,0,7,8,0,4,10,6,3,2] [] [] t132470 = true := by
  dsimp only [t132470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169195_ok]
  decide +kernel
def t132469 : CertTree := (.advance 7 10 t169194)
theorem t132469_ok : checkTreeNode 11 72 11 [1,0,7,8,10,4,0,6,3,2] [] [] t132469 = true := by
  dsimp only [t132469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169194_ok]
  decide +kernel
def t132468 : CertTree := (.conflictDup 0 2 7 10)
theorem t132468_ok : checkTreeNode 11 72 11 [1,10,7,8,0,4,0,6,3,2] [] [] t132468 = true := by
  decide +kernel
def t132467 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t132467_ok : checkTreeNode 11 72 11 [1,0,7,8,0,4,0,6,3,2] [10] [] t132467 = true := by
  decide +kernel
def t92808 : CertTree := (.conflictDup 5 7 7 9)
theorem t92808_ok : checkTreeNode 11 72 10 [1,6,0,0,0,8,4,9,3,2] [] [] t92808 = true := by
  decide +kernel
def t92807 : CertTree := (.branch false t132540 [(2,t132541),(3,t132542),(7,t132543)])
theorem t92807_ok : checkTreeNode 11 72 10 [1,6,0,0,9,8,4,0,3,2] [] [] t92807 = true := by
  dsimp only [t92807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132540_ok,t132541_ok,t132542_ok,t132543_ok]
  decide +kernel
def t92806 : CertTree := (.branch false t132536 [(2,t132537),(4,t132538),(7,t132539)])
theorem t92806_ok : checkTreeNode 11 72 10 [1,6,0,9,0,8,4,0,3,2] [] [] t92806 = true := by
  dsimp only [t92806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132536_ok,t132537_ok,t132538_ok,t132539_ok]
  decide +kernel
def t92805 : CertTree := (.branch false t132532 [(3,t132533),(4,t132534),(7,t132535)])
theorem t92805_ok : checkTreeNode 11 72 10 [1,6,9,0,0,8,4,0,3,2] [] [] t92805 = true := by
  dsimp only [t92805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132532_ok,t132533_ok,t132534_ok,t132535_ok]
  decide +kernel
def t92804 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t92804_ok : checkTreeNode 11 72 10 [1,6,0,0,0,8,4,0,3,2] [9] [] t92804 = true := by
  decide +kernel
def t92803 : CertTree := (.branch false t132528 [(2,t132529),(3,t132530),(5,t132531)])
theorem t92803_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,4,9,3,2] [] [] t92803 = true := by
  dsimp only [t92803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132528_ok,t132529_ok,t132530_ok,t132531_ok]
  decide +kernel
def t92802 : CertTree := (.branch false t132524 [(2,t132525),(3,t132526),(7,t132527)])
theorem t92802_ok : checkTreeNode 11 72 10 [1,6,0,0,8,9,4,0,3,2] [] [] t92802 = true := by
  dsimp only [t92802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132524_ok,t132525_ok,t132526_ok,t132527_ok]
  decide +kernel
def t92801 : CertTree := (.branch false t132520 [(2,t132521),(5,t132522),(7,t132523)])
theorem t92801_ok : checkTreeNode 11 72 10 [1,6,0,9,8,0,4,0,3,2] [] [] t92801 = true := by
  dsimp only [t92801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132520_ok,t132521_ok,t132522_ok,t132523_ok]
  decide +kernel
def t92800 : CertTree := (.branch false t132516 [(3,t132517),(5,t132518),(7,t132519)])
theorem t92800_ok : checkTreeNode 11 72 10 [1,6,9,0,8,0,4,0,3,2] [] [] t92800 = true := by
  dsimp only [t92800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132516_ok,t132517_ok,t132518_ok,t132519_ok]
  decide +kernel
def t92799 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b24318818c2),(3333,p 0x18c61218c6)] [])
theorem t92799_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,4,0,3,2] [9] [] t92799 = true := by
  decide +kernel
def t92798 : CertTree := (.branch false t132512 [(2,t132513),(4,t132514),(5,t132515)])
theorem t92798_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,4,9,3,2] [] [] t92798 = true := by
  dsimp only [t92798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132512_ok,t132513_ok,t132514_ok,t132515_ok]
  decide +kernel
def t92797 : CertTree := (.branch false t132508 [(2,t132509),(4,t132510),(7,t132511)])
theorem t92797_ok : checkTreeNode 11 72 10 [1,6,0,8,0,9,4,0,3,2] [] [] t92797 = true := by
  dsimp only [t92797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132508_ok,t132509_ok,t132510_ok,t132511_ok]
  decide +kernel
def t92796 : CertTree := (.branch false t132504 [(2,t132505),(5,t132506),(7,t132507)])
theorem t92796_ok : checkTreeNode 11 72 10 [1,6,0,8,9,0,4,0,3,2] [] [] t92796 = true := by
  dsimp only [t92796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132504_ok,t132505_ok,t132506_ok,t132507_ok]
  decide +kernel
def t92795 : CertTree := (.branch false t132500 [(4,t132501),(5,t132502),(7,t132503)])
theorem t92795_ok : checkTreeNode 11 72 10 [1,6,9,8,0,0,4,0,3,2] [] [] t92795 = true := by
  dsimp only [t92795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132500_ok,t132501_ok,t132502_ok,t132503_ok]
  decide +kernel
def t92794 : CertTree := (.branch false t132495 [(2,t132496),(4,t132497),(5,t132498),(7,t132499)])
theorem t92794_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,4,0,3,2] [9] [] t92794 = true := by
  dsimp only [t92794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132495_ok,t132496_ok,t132497_ok,t132498_ok,t132499_ok]
  decide +kernel
def t92793 : CertTree := (.conflictDup 1 3 7 10)
theorem t92793_ok : checkTreeNode 11 72 10 [1,6,8,0,0,0,4,9,3,2] [] [] t92793 = true := by
  decide +kernel
def t92792 : CertTree := (.branch false t132491 [(3,t132492),(4,t132493),(7,t132494)])
theorem t92792_ok : checkTreeNode 11 72 10 [1,6,8,0,0,9,4,0,3,2] [] [] t92792 = true := by
  dsimp only [t92792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132491_ok,t132492_ok,t132493_ok,t132494_ok]
  decide +kernel
def t92791 : CertTree := (.branch false t132487 [(3,t132488),(5,t132489),(7,t132490)])
theorem t92791_ok : checkTreeNode 11 72 10 [1,6,8,0,9,0,4,0,3,2] [] [] t92791 = true := by
  dsimp only [t92791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132487_ok,t132488_ok,t132489_ok,t132490_ok]
  decide +kernel
def t92790 : CertTree := (.branch false t132483 [(4,t132484),(5,t132485),(7,t132486)])
theorem t92790_ok : checkTreeNode 11 72 10 [1,6,8,9,0,0,4,0,3,2] [] [] t92790 = true := by
  dsimp only [t92790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132483_ok,t132484_ok,t132485_ok,t132486_ok]
  decide +kernel
def t92789 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e58841842082102),(2857,p 0x6962108)] [])
theorem t92789_ok : checkTreeNode 11 72 10 [1,6,8,0,0,0,4,0,3,2] [9] [] t92789 = true := by
  decide +kernel
def t92788 : CertTree := (.branch false t132479 [(1,t132480),(2,t132481),(6,t132482)])
theorem t92788_ok : checkTreeNode 11 72 10 [1,0,0,7,8,4,0,6,3,2] [] [] t92788 = true := by
  dsimp only [t92788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132479_ok,t132480_ok,t132481_ok,t132482_ok]
  decide +kernel
def t92787 : CertTree := (.branch false t132475 [(1,t132476),(4,t132477),(6,t132478)])
theorem t92787_ok : checkTreeNode 11 72 10 [1,0,8,7,0,4,0,6,3,2] [] [] t92787 = true := by
  dsimp only [t92787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132475_ok,t132476_ok,t132477_ok,t132478_ok]
  decide +kernel
def t92786 : CertTree := (.branch false t132471 [(1,t132472),(3,t132473),(6,t132474)])
theorem t92786_ok : checkTreeNode 11 72 10 [1,0,7,0,8,4,0,6,3,2] [] [] t92786 = true := by
  dsimp only [t92786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132471_ok,t132472_ok,t132473_ok,t132474_ok]
  decide +kernel
def t92785 : CertTree := (.branch false t132467 [(1,t132468),(4,t132469),(6,t132470)])
theorem t92785_ok : checkTreeNode 11 72 10 [1,0,7,8,0,4,0,6,3,2] [] [] t92785 = true := by
  dsimp only [t92785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132467_ok,t132468_ok,t132469_ok,t132470_ok]
  decide +kernel
def t56116 : CertTree := (.dual 1 [(1,p 0x1a59218c6)] [])
theorem t56116_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,4,8,3,2] [] [] t56116 = true := by
  decide +kernel
def t56115 : CertTree := (.branch false t92804 [(2,t92805),(3,t92806),(4,t92807),(7,t92808)])
theorem t56115_ok : checkTreeNode 11 72 9 [1,6,0,0,0,8,4,0,3,2] [] [] t56115 = true := by
  dsimp only [t56115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92804_ok,t92805_ok,t92806_ok,t92807_ok,t92808_ok]
  decide +kernel
def t56114 : CertTree := (.branch false t92799 [(2,t92800),(3,t92801),(5,t92802),(7,t92803)])
theorem t56114_ok : checkTreeNode 11 72 9 [1,6,0,0,8,0,4,0,3,2] [] [] t56114 = true := by
  dsimp only [t56114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92799_ok,t92800_ok,t92801_ok,t92802_ok,t92803_ok]
  decide +kernel
def t56113 : CertTree := (.branch false t92794 [(2,t92795),(4,t92796),(5,t92797),(7,t92798)])
theorem t56113_ok : checkTreeNode 11 72 9 [1,6,0,8,0,0,4,0,3,2] [] [] t56113 = true := by
  dsimp only [t56113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92794_ok,t92795_ok,t92796_ok,t92797_ok,t92798_ok]
  decide +kernel
def t56112 : CertTree := (.branch false t92789 [(3,t92790),(4,t92791),(5,t92792),(7,t92793)])
theorem t56112_ok : checkTreeNode 11 72 9 [1,6,8,0,0,0,4,0,3,2] [] [] t56112 = true := by
  dsimp only [t56112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92789_ok,t92790_ok,t92791_ok,t92792_ok,t92793_ok]
  decide +kernel
def t56111 : CertTree := (.dual 10002 [(1667,p 0xa94838f3cb24318818c2),(3333,p 0x1a59218c6)] [])
theorem t56111_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,4,0,3,2] [8] [] t56111 = true := by
  decide +kernel
def t56110 : CertTree := (.dual 16 [(1,p 0x3c72904922082),(1,p 0x3c62904922082),(1,p 0x3c629048e1882)] [])
theorem t56110_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,8,6,3,2] [] [] t56110 = true := by
  decide +kernel
def t56109 : CertTree := (.advance 7 9 t92788)
theorem t56109_ok : checkTreeNode 11 72 9 [1,0,0,7,8,4,0,6,3,2] [] [] t56109 = true := by
  dsimp only [t56109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92788_ok]
  decide +kernel
def t56108 : CertTree := (.advance 7 9 t92787)
theorem t56108_ok : checkTreeNode 11 72 9 [1,0,8,7,0,4,0,6,3,2] [] [] t56108 = true := by
  dsimp only [t56108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92787_ok]
  decide +kernel
def t56107 : CertTree := (.conflictDup 0 2 7 9)
theorem t56107_ok : checkTreeNode 11 72 9 [1,8,0,7,0,4,0,6,3,2] [] [] t56107 = true := by
  decide +kernel
def t56106 : CertTree := (.dual 8 [(1,p 0x2a41cc3c62905922082),(1,p 0xe738629438a1082)] [])
theorem t56106_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,0,6,3,2] [8] [] t56106 = true := by
  decide +kernel
def t56105 : CertTree := (.dual 8 [(1,p 0x3cb14830e1882),(1,p 0x34b10830e1882),(1,p 0x2108)] [])
theorem t56105_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,8,6,3,2] [] [] t56105 = true := by
  decide +kernel
def t56104 : CertTree := (.advance 7 9 t92786)
theorem t56104_ok : checkTreeNode 11 72 9 [1,0,7,0,8,4,0,6,3,2] [] [] t56104 = true := by
  dsimp only [t56104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92786_ok]
  decide +kernel
def t56103 : CertTree := (.advance 7 9 t92785)
theorem t56103_ok : checkTreeNode 11 72 9 [1,0,7,8,0,4,0,6,3,2] [] [] t56103 = true := by
  dsimp only [t56103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92785_ok]
  decide +kernel
def t56102 : CertTree := (.conflictDup 0 2 7 9)
theorem t56102_ok : checkTreeNode 11 72 9 [1,8,7,0,0,4,0,6,3,2] [] [] t56102 = true := by
  decide +kernel
def t56101 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t56101_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,0,6,3,2] [8] [] t56101 = true := by
  decide +kernel
def t28939 : CertTree := (.branch false t56111 [(2,t56112),(3,t56113),(4,t56114),(5,t56115),(7,t56116)])
theorem t28939_ok : checkTreeNode 11 72 8 [1,6,0,0,0,0,4,0,3,2] [] [] t28939 = true := by
  dsimp only [t28939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56111_ok,t56112_ok,t56113_ok,t56114_ok,t56115_ok,t56116_ok]
  decide +kernel
def t28938 : CertTree := (.conflictDup 5 7 7 10)
theorem t28938_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,7,6,3,2] [] [] t28938 = true := by
  decide +kernel
def t28937 : CertTree := (.conflictDup 4 6 7 10)
theorem t28937_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,0,6,3,2] [] [] t28937 = true := by
  decide +kernel
def t28936 : CertTree := (.branch false t56106 [(1,t56107),(2,t56108),(4,t56109),(6,t56110)])
theorem t28936_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,0,6,3,2] [] [] t28936 = true := by
  dsimp only [t28936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56106_ok,t56107_ok,t56108_ok,t56109_ok,t56110_ok]
  decide +kernel
def t28935 : CertTree := (.branch false t56101 [(1,t56102),(3,t56103),(4,t56104),(6,t56105)])
theorem t28935_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,0,6,3,2] [] [] t28935 = true := by
  dsimp only [t28935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56101_ok,t56102_ok,t56103_ok,t56104_ok,t56105_ok]
  decide +kernel
def t28934 : CertTree := (.dual 1 [(1,p 0x739c59218c6)] [])
theorem t28934_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,0,6,3,2] [] [] t28934 = true := by
  decide +kernel
def t28933 : CertTree := (.dual 8 [(1,p 0x54839879a5922082),(1,p 0x739c69238a1082)] [])
theorem t28933_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,0,6,3,2] [7] [] t28933 = true := by
  decide +kernel
def t12075 : CertTree := (.advance 0 2 t28939)
theorem t12075_ok : checkTreeNode 11 72 7 [1,6,0,0,0,0,4,0,3,2] [] [] t12075 = true := by
  dsimp only [t12075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28939_ok]
  decide +kernel
def t12074 : CertTree := (.dual 10001 [(1087,p 0x1529072279a5922082),(217,p 0x1529071e79a48e1882),(218,p 0x1525071e79648e1882),(652,p 0x1e59238a1082),(217,p 0x34b10840a1082)] [])
theorem t12074_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,4,0,3,2] [6] [] t12074 = true := by
  decide +kernel
def t12073 : CertTree := (.branch false t28933 [(1,t28934),(2,t28935),(3,t28936),(4,t28937),(6,t28938)])
theorem t12073_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,6,3,2] [] [] t12073 = true := by
  dsimp only [t12073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28933_ok,t28934_ok,t28935_ok,t28936_ok,t28937_ok,t28938_ok]
  decide +kernel
end Pure11L72
