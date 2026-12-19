import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229365 : CertTree := (.conflictDup 4 7 7 9)
theorem t229365_ok : checkTreeNode 11 72 17 [1,9,14,6,7,4,8,16,3,2] [15] [] t229365 = true := by
  decide +kernel
def t229364 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229364_ok : checkTreeNode 11 72 17 [1,9,14,6,7,4,8,0,3,2] [16,15] [] t229364 = true := by
  decide +kernel
def t229363 : CertTree := (.conflictDup 0 3 6 9)
theorem t229363_ok : checkTreeNode 11 72 17 [1,9,16,6,7,4,8,15,3,2] [14] [] t229363 = true := by
  decide +kernel
def t229362 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229362_ok : checkTreeNode 11 72 17 [1,9,0,6,7,4,8,15,3,2] [16,14] [] t229362 = true := by
  decide +kernel
def t227426 : CertTree := (.conflictDup 3 6 7 9)
theorem t227426_ok : checkTreeNode 11 72 16 [1,9,0,6,8,4,7,15,3,2] [13] [] t227426 = true := by
  decide +kernel
def t227425 : CertTree := (.conflictDup 0 3 3 7)
theorem t227425_ok : checkTreeNode 11 72 16 [1,9,15,6,8,4,7,0,3,2] [13] [] t227425 = true := by
  decide +kernel
def t227424 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227424_ok : checkTreeNode 11 72 16 [1,9,0,6,8,4,7,0,3,2] [15,13] [] t227424 = true := by
  decide +kernel
def t227423 : CertTree := (.conflictDup 2 4 7 10)
theorem t227423_ok : checkTreeNode 11 72 16 [1,9,14,6,7,4,8,15,3,2] [] [] t227423 = true := by
  decide +kernel
def t227422 : CertTree := (.branch false t229364 [(7,t229365)])
theorem t227422_ok : checkTreeNode 11 72 16 [1,9,14,6,7,4,8,0,3,2] [15] [] t227422 = true := by
  dsimp only [t227422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229364_ok,t229365_ok]
  decide +kernel
def t227421 : CertTree := (.branch false t229362 [(2,t229363)])
theorem t227421_ok : checkTreeNode 11 72 16 [1,9,0,6,7,4,8,15,3,2] [14] [] t227421 = true := by
  dsimp only [t227421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229362_ok,t229363_ok]
  decide +kernel
def t227420 : CertTree := (.conflictDup 0 3 3 7)
theorem t227420_ok : checkTreeNode 11 72 16 [1,9,15,6,7,4,8,0,3,2] [14] [] t227420 = true := by
  decide +kernel
def t227419 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227419_ok : checkTreeNode 11 72 16 [1,9,0,6,7,4,8,0,3,2] [15,14] [] t227419 = true := by
  decide +kernel
def t227418 : CertTree := (.conflictDup 3 5 7 10)
theorem t227418_ok : checkTreeNode 11 72 16 [1,9,7,6,14,4,8,15,3,2] [11] [] t227418 = true := by
  decide +kernel
def t227417 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227417_ok : checkTreeNode 11 72 16 [1,9,7,6,14,4,8,0,3,2] [15,11] [] t227417 = true := by
  decide +kernel
def t227416 : CertTree := (.conflictDup 3 6 7 10)
theorem t227416_ok : checkTreeNode 11 72 16 [1,7,11,6,10,4,9,15,3,2] [12] [] t227416 = true := by
  decide +kernel
def t227415 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227415_ok : checkTreeNode 11 72 16 [1,7,11,6,10,4,9,0,3,2] [15,12] [] t227415 = true := by
  decide +kernel
def t223793 : CertTree := (.conflictDup 0 4 6 10)
theorem t223793_ok : checkTreeNode 11 72 15 [1,8,11,6,0,4,14,7,3,2] [13] [] t223793 = true := by
  decide +kernel
def t223792 : CertTree := (.conflictDup 0 3 3 5)
theorem t223792_ok : checkTreeNode 11 72 15 [1,8,11,6,14,4,0,7,3,2] [13] [] t223792 = true := by
  decide +kernel
def t223791 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t223791_ok : checkTreeNode 11 72 15 [1,8,11,6,0,4,0,7,3,2] [14,13] [] t223791 = true := by
  decide +kernel
def t223790 : CertTree := (.branch false t227424 [(2,t227425),(7,t227426)])
theorem t223790_ok : checkTreeNode 11 72 15 [1,9,0,6,8,4,7,0,3,2] [13] [] t223790 = true := by
  dsimp only [t223790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227424_ok,t227425_ok,t227426_ok]
  decide +kernel
def t223789 : CertTree := (.conflictDup 4 7 7 10)
theorem t223789_ok : checkTreeNode 11 72 15 [1,9,0,6,7,4,8,14,3,2] [] [] t223789 = true := by
  decide +kernel
def t223788 : CertTree := (.branch false t227422 [(7,t227423)])
theorem t223788_ok : checkTreeNode 11 72 15 [1,9,14,6,7,4,8,0,3,2] [] [] t223788 = true := by
  dsimp only [t223788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227422_ok,t227423_ok]
  decide +kernel
def t223787 : CertTree := (.branch false t227419 [(2,t227420),(7,t227421)])
theorem t223787_ok : checkTreeNode 11 72 15 [1,9,0,6,7,4,8,0,3,2] [14] [] t223787 = true := by
  dsimp only [t223787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227419_ok,t227420_ok,t227421_ok]
  decide +kernel
def t223786 : CertTree := (.conflictDup 0 3 7 9)
theorem t223786_ok : checkTreeNode 11 72 15 [1,9,7,6,0,4,8,14,3,2] [11] [] t223786 = true := by
  decide +kernel
def t223785 : CertTree := (.branch false t227417 [(7,t227418)])
theorem t223785_ok : checkTreeNode 11 72 15 [1,9,7,6,14,4,8,0,3,2] [11] [] t223785 = true := by
  dsimp only [t223785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227417_ok,t227418_ok]
  decide +kernel
def t223784 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223784_ok : checkTreeNode 11 72 15 [1,9,7,6,0,4,8,0,3,2] [14,11] [] t223784 = true := by
  decide +kernel
def t223783 : CertTree := (.branch false t227415 [(7,t227416)])
theorem t223783_ok : checkTreeNode 11 72 15 [1,7,11,6,10,4,9,0,3,2] [12] [] t223783 = true := by
  dsimp only [t223783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227415_ok,t227416_ok]
  decide +kernel
def t223782 : CertTree := (.conflictDup 1 3 7 10)
theorem t223782_ok : checkTreeNode 11 72 15 [1,7,12,6,11,4,9,14,3,2] [10] [] t223782 = true := by
  decide +kernel
def t223781 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223781_ok : checkTreeNode 11 72 15 [1,7,12,6,11,4,9,0,3,2] [14,10] [] t223781 = true := by
  decide +kernel
def t215155 : CertTree := (.conflictDup 3 6 6 10)
theorem t215155_ok : checkTreeNode 11 72 14 [1,8,0,6,13,4,11,7,3,2] [] [] t215155 = true := by
  decide +kernel
def t215154 : CertTree := (.conflictDup 1 3 6 9)
theorem t215154_ok : checkTreeNode 11 72 14 [1,8,13,6,0,4,11,7,3,2] [] [] t215154 = true := by
  decide +kernel
def t215153 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t215153_ok : checkTreeNode 11 72 14 [1,8,0,6,0,4,11,7,3,2] [13] [] t215153 = true := by
  decide +kernel
def t215152 : CertTree := (.conflictDup 3 5 5 7)
theorem t215152_ok : checkTreeNode 11 72 14 [1,8,0,6,11,4,13,7,3,2] [] [] t215152 = true := by
  decide +kernel
def t215151 : CertTree := (.conflictDup 1 3 3 6)
theorem t215151_ok : checkTreeNode 11 72 14 [1,8,13,6,11,4,0,7,3,2] [] [] t215151 = true := by
  decide +kernel
def t215150 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t215150_ok : checkTreeNode 11 72 14 [1,8,0,6,11,4,0,7,3,2] [13] [] t215150 = true := by
  decide +kernel
def t215149 : CertTree := (.conflictDup 1 4 6 10)
theorem t215149_ok : checkTreeNode 11 72 14 [1,8,11,6,0,4,13,7,3,2] [] [] t215149 = true := by
  decide +kernel
def t215148 : CertTree := (.conflictDup 2 4 4 6)
theorem t215148_ok : checkTreeNode 11 72 14 [1,8,11,6,13,4,0,7,3,2] [] [] t215148 = true := by
  decide +kernel
def t215147 : CertTree := (.branch false t223791 [(4,t223792),(6,t223793)])
theorem t215147_ok : checkTreeNode 11 72 14 [1,8,11,6,0,4,0,7,3,2] [13] [] t215147 = true := by
  dsimp only [t215147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223791_ok,t223792_ok,t223793_ok]
  decide +kernel
def t215146 : CertTree := (.conflictDup 3 6 7 10)
theorem t215146_ok : checkTreeNode 11 72 14 [1,9,0,6,8,4,7,13,3,2] [] [] t215146 = true := by
  decide +kernel
def t215145 : CertTree := (.conflictDup 2 4 4 7)
theorem t215145_ok : checkTreeNode 11 72 14 [1,9,13,6,8,4,7,0,3,2] [] [] t215145 = true := by
  decide +kernel
def t215144 : CertTree := (.advance 3 5 t223790)
theorem t215144_ok : checkTreeNode 11 72 14 [1,9,0,6,8,4,7,0,3,2] [13] [] t215144 = true := by
  dsimp only [t215144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223790_ok]
  decide +kernel
def t215143 : CertTree := (.conflictDup 0 3 7 10)
theorem t215143_ok : checkTreeNode 11 72 14 [1,9,8,6,0,4,7,13,3,2] [12] [] t215143 = true := by
  decide +kernel
def t215142 : CertTree := (.conflictDup 0 4 4 7)
theorem t215142_ok : checkTreeNode 11 72 14 [1,9,8,6,13,4,7,0,3,2] [12] [] t215142 = true := by
  decide +kernel
def t215141 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215141_ok : checkTreeNode 11 72 14 [1,9,8,6,0,4,7,0,3,2] [13,12] [] t215141 = true := by
  decide +kernel
def t215140 : CertTree := (.conflictDup 0 3 6 9)
theorem t215140_ok : checkTreeNode 11 72 14 [1,8,13,6,10,4,7,12,3,2] [] [] t215140 = true := by
  decide +kernel
def t215139 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215139_ok : checkTreeNode 11 72 14 [1,8,0,6,10,4,7,12,3,2] [13] [] t215139 = true := by
  decide +kernel
def t215138 : CertTree := (.conflictDup 3 5 7 9)
theorem t215138_ok : checkTreeNode 11 72 14 [1,8,0,6,10,4,7,13,3,2] [12] [] t215138 = true := by
  decide +kernel
def t215137 : CertTree := (.conflictDup 1 3 4 7)
theorem t215137_ok : checkTreeNode 11 72 14 [1,8,13,6,10,4,7,0,3,2] [12] [] t215137 = true := by
  decide +kernel
def t215136 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215136_ok : checkTreeNode 11 72 14 [1,8,0,6,10,4,7,0,3,2] [13,12] [] t215136 = true := by
  decide +kernel
def t215135 : CertTree := (.conflictDup 1 3 7 10)
theorem t215135_ok : checkTreeNode 11 72 14 [1,8,10,6,0,4,7,13,3,2] [12] [] t215135 = true := by
  decide +kernel
def t215134 : CertTree := (.conflictDup 1 4 4 7)
theorem t215134_ok : checkTreeNode 11 72 14 [1,8,10,6,13,4,7,0,3,2] [12] [] t215134 = true := by
  decide +kernel
def t215133 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215133_ok : checkTreeNode 11 72 14 [1,8,10,6,0,4,7,0,3,2] [13,12] [] t215133 = true := by
  decide +kernel
def t215132 : CertTree := (.branch false t223787 [(2,t223788),(7,t223789)])
theorem t215132_ok : checkTreeNode 11 72 14 [1,9,0,6,7,4,8,0,3,2] [] [] t215132 = true := by
  dsimp only [t215132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223787_ok,t223788_ok,t223789_ok]
  decide +kernel
def t215131 : CertTree := (.branch false t223784 [(4,t223785),(7,t223786)])
theorem t215131_ok : checkTreeNode 11 72 14 [1,9,7,6,0,4,8,0,3,2] [11] [] t215131 = true := by
  dsimp only [t215131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223784_ok,t223785_ok,t223786_ok]
  decide +kernel
def t215130 : CertTree := (.advance 4 6 t223783)
theorem t215130_ok : checkTreeNode 11 72 14 [1,7,11,6,10,4,9,0,3,2] [12] [] t215130 = true := by
  dsimp only [t215130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223783_ok]
  decide +kernel
def t215129 : CertTree := (.branch false t223781 [(7,t223782)])
theorem t215129_ok : checkTreeNode 11 72 14 [1,7,12,6,11,4,9,0,3,2] [10] [] t215129 = true := by
  dsimp only [t215129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223781_ok,t223782_ok]
  decide +kernel
def t197374 : CertTree := (.branch false t215153 [(2,t215154),(4,t215155)])
theorem t197374_ok : checkTreeNode 11 72 13 [1,8,0,6,0,4,11,7,3,2] [] [] t197374 = true := by
  dsimp only [t197374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215153_ok,t215154_ok,t215155_ok]
  decide +kernel
def t197373 : CertTree := (.branch false t215150 [(2,t215151),(6,t215152)])
theorem t197373_ok : checkTreeNode 11 72 13 [1,8,0,6,11,4,0,7,3,2] [] [] t197373 = true := by
  dsimp only [t197373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215150_ok,t215151_ok,t215152_ok]
  decide +kernel
def t197372 : CertTree := (.branch false t215147 [(4,t215148),(6,t215149)])
theorem t197372_ok : checkTreeNode 11 72 13 [1,8,11,6,0,4,0,7,3,2] [] [] t197372 = true := by
  dsimp only [t197372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215147_ok,t215148_ok,t215149_ok]
  decide +kernel
def t197371 : CertTree := (.branch false t215144 [(2,t215145),(7,t215146)])
theorem t197371_ok : checkTreeNode 11 72 13 [1,9,0,6,8,4,7,0,3,2] [] [] t197371 = true := by
  dsimp only [t197371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215144_ok,t215145_ok,t215146_ok]
  decide +kernel
def t197370 : CertTree := (.conflictDup 1 3 7 10)
theorem t197370_ok : checkTreeNode 11 72 13 [1,9,8,6,0,4,7,12,3,2] [] [] t197370 = true := by
  decide +kernel
def t197369 : CertTree := (.conflictDup 1 4 4 7)
theorem t197369_ok : checkTreeNode 11 72 13 [1,9,8,6,12,4,7,0,3,2] [] [] t197369 = true := by
  decide +kernel
def t197368 : CertTree := (.branch false t215141 [(4,t215142),(7,t215143)])
theorem t197368_ok : checkTreeNode 11 72 13 [1,9,8,6,0,4,7,0,3,2] [12] [] t197368 = true := by
  dsimp only [t197368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215141_ok,t215142_ok,t215143_ok]
  decide +kernel
def t197367 : CertTree := (.conflictDup 3 6 6 10)
theorem t197367_ok : checkTreeNode 11 72 13 [1,8,0,6,12,4,7,10,3,2] [] [] t197367 = true := by
  decide +kernel
def t197366 : CertTree := (.conflictDup 1 3 6 9)
theorem t197366_ok : checkTreeNode 11 72 13 [1,8,12,6,0,4,7,10,3,2] [] [] t197366 = true := by
  decide +kernel
def t197365 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t197365_ok : checkTreeNode 11 72 13 [1,8,0,6,0,4,7,10,3,2] [12] [] t197365 = true := by
  decide +kernel
def t197364 : CertTree := (.branch false t215139 [(2,t215140)])
theorem t197364_ok : checkTreeNode 11 72 13 [1,8,0,6,10,4,7,12,3,2] [] [] t197364 = true := by
  dsimp only [t197364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215139_ok,t215140_ok]
  decide +kernel
def t197363 : CertTree := (.conflictDup 0 3 4 7)
theorem t197363_ok : checkTreeNode 11 72 13 [1,8,12,6,10,4,7,0,3,2] [] [] t197363 = true := by
  decide +kernel
def t197362 : CertTree := (.branch false t215136 [(2,t215137),(7,t215138)])
theorem t197362_ok : checkTreeNode 11 72 13 [1,8,0,6,10,4,7,0,3,2] [12] [] t197362 = true := by
  dsimp only [t197362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215136_ok,t215137_ok,t215138_ok]
  decide +kernel
def t197361 : CertTree := (.conflictDup 1 4 6 10)
theorem t197361_ok : checkTreeNode 11 72 13 [1,8,10,6,0,4,7,12,3,2] [] [] t197361 = true := by
  decide +kernel
def t197360 : CertTree := (.conflictDup 2 4 4 6)
theorem t197360_ok : checkTreeNode 11 72 13 [1,8,10,6,12,4,7,0,3,2] [] [] t197360 = true := by
  decide +kernel
def t197359 : CertTree := (.branch false t215133 [(4,t215134),(7,t215135)])
theorem t197359_ok : checkTreeNode 11 72 13 [1,8,10,6,0,4,7,0,3,2] [12] [] t197359 = true := by
  dsimp only [t197359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215133_ok,t215134_ok,t215135_ok]
  decide +kernel
def t197358 : CertTree := (.advance 3 5 t215132)
theorem t197358_ok : checkTreeNode 11 72 13 [1,9,0,6,7,4,8,0,3,2] [] [] t197358 = true := by
  dsimp only [t197358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215132_ok]
  decide +kernel
def t197357 : CertTree := (.conflictDup 3 6 7 10)
theorem t197357_ok : checkTreeNode 11 72 13 [1,8,0,6,7,4,10,12,3,2] [] [] t197357 = true := by
  decide +kernel
def t197356 : CertTree := (.conflictDup 0 3 4 7)
theorem t197356_ok : checkTreeNode 11 72 13 [1,8,12,6,7,4,10,0,3,2] [] [] t197356 = true := by
  decide +kernel
def t197355 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197355_ok : checkTreeNode 11 72 13 [1,8,0,6,7,4,10,0,3,2] [12] [] t197355 = true := by
  decide +kernel
def t197354 : CertTree := (.conflictDup 3 6 7 10)
theorem t197354_ok : checkTreeNode 11 72 13 [1,8,10,6,7,4,0,12,3,2] [] [] t197354 = true := by
  decide +kernel
def t197353 : CertTree := (.conflictDup 2 4 5 7)
theorem t197353_ok : checkTreeNode 11 72 13 [1,8,10,6,7,4,12,0,3,2] [] [] t197353 = true := by
  decide +kernel
def t197352 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t197352_ok : checkTreeNode 11 72 13 [1,8,10,6,7,4,0,0,3,2] [12] [] t197352 = true := by
  decide +kernel
def t197351 : CertTree := (.advance 2 4 t215131)
theorem t197351_ok : checkTreeNode 11 72 13 [1,9,7,6,0,4,8,0,3,2] [11] [] t197351 = true := by
  dsimp only [t197351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215131_ok]
  decide +kernel
def t197350 : CertTree := (.conflictDup 2 4 7 10)
theorem t197350_ok : checkTreeNode 11 72 13 [1,7,11,6,10,4,9,12,3,2] [] [] t197350 = true := by
  decide +kernel
def t197349 : CertTree := (.advance 5 7 t215130)
theorem t197349_ok : checkTreeNode 11 72 13 [1,7,11,6,10,4,9,0,3,2] [12] [] t197349 = true := by
  dsimp only [t197349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215130_ok]
  decide +kernel
def t197348 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t197348_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,9,12,3,2] [11] [] t197348 = true := by
  decide +kernel
def t197347 : CertTree := (.conflictDup 0 3 3 6)
theorem t197347_ok : checkTreeNode 11 72 13 [1,7,12,6,10,4,9,0,3,2] [11] [] t197347 = true := by
  decide +kernel
def t197346 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197346_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,9,0,3,2] [12,11] [] t197346 = true := by
  decide +kernel
def t197345 : CertTree := (.conflictDup 1 3 7 10)
theorem t197345_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,9,12,3,2] [11] [] t197345 = true := by
  decide +kernel
def t197344 : CertTree := (.conflictDup 2 4 4 6)
theorem t197344_ok : checkTreeNode 11 72 13 [1,7,10,6,12,4,9,0,3,2] [11] [] t197344 = true := by
  decide +kernel
def t197343 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197343_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,9,0,3,2] [12,11] [] t197343 = true := by
  decide +kernel
def t197342 : CertTree := (.conflictDup 3 5 7 10)
theorem t197342_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,9,12,3,2] [10] [] t197342 = true := by
  decide +kernel
def t197341 : CertTree := (.advance 5 7 t215129)
theorem t197341_ok : checkTreeNode 11 72 13 [1,7,12,6,11,4,9,0,3,2] [10] [] t197341 = true := by
  dsimp only [t197341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215129_ok]
  decide +kernel
def t197340 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197340_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,9,0,3,2] [12,10] [] t197340 = true := by
  decide +kernel
def t197339 : CertTree := (.conflictDup 2 4 7 10)
theorem t197339_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,9,12,3,2] [10] [] t197339 = true := by
  decide +kernel
def t197338 : CertTree := (.conflictDup 0 4 4 7)
theorem t197338_ok : checkTreeNode 11 72 13 [1,7,11,6,12,4,9,0,3,2] [10] [] t197338 = true := by
  decide +kernel
def t197337 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197337_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,9,0,3,2] [12,10] [] t197337 = true := by
  decide +kernel
def t197336 : CertTree := (.conflictDup 3 5 7 9)
theorem t197336_ok : checkTreeNode 11 72 13 [1,7,0,6,9,4,10,12,3,2] [11] [] t197336 = true := by
  decide +kernel
def t197335 : CertTree := (.conflictDup 1 3 3 6)
theorem t197335_ok : checkTreeNode 11 72 13 [1,7,12,6,9,4,10,0,3,2] [11] [] t197335 = true := by
  decide +kernel
def t197334 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197334_ok : checkTreeNode 11 72 13 [1,7,0,6,9,4,10,0,3,2] [12,11] [] t197334 = true := by
  decide +kernel
def t197333 : CertTree := (.conflictDup 0 3 7 10)
theorem t197333_ok : checkTreeNode 11 72 13 [1,7,9,6,0,4,10,12,3,2] [11] [] t197333 = true := by
  decide +kernel
def t197332 : CertTree := (.conflictDup 1 3 4 6)
theorem t197332_ok : checkTreeNode 11 72 13 [1,7,9,6,12,4,10,0,3,2] [11] [] t197332 = true := by
  decide +kernel
def t197331 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197331_ok : checkTreeNode 11 72 13 [1,7,9,6,0,4,10,0,3,2] [12,11] [] t197331 = true := by
  decide +kernel
def t197330 : CertTree := (.conflictDup 3 5 7 10)
theorem t197330_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,10,12,3,2] [9] [] t197330 = true := by
  decide +kernel
def t197329 : CertTree := (.conflictDup 1 4 4 7)
theorem t197329_ok : checkTreeNode 11 72 13 [1,7,12,6,11,4,10,0,3,2] [9] [] t197329 = true := by
  decide +kernel
def t197328 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197328_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,10,0,3,2] [12,9] [] t197328 = true := by
  decide +kernel
def t197327 : CertTree := (.conflictDup 2 4 7 10)
theorem t197327_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,10,12,3,2] [9] [] t197327 = true := by
  decide +kernel
def t197326 : CertTree := (.conflictDup 1 3 3 5)
theorem t197326_ok : checkTreeNode 11 72 13 [1,7,11,6,12,4,10,0,3,2] [9] [] t197326 = true := by
  decide +kernel
def t197325 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197325_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,10,0,3,2] [12,9] [] t197325 = true := by
  decide +kernel
def t197324 : CertTree := (.conflictDup 5 7 7 9)
theorem t197324_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,11,12,3,2] [9] [] t197324 = true := by
  decide +kernel
def t197323 : CertTree := (.conflictDup 1 4 4 7)
theorem t197323_ok : checkTreeNode 11 72 13 [1,7,12,6,10,4,11,0,3,2] [9] [] t197323 = true := by
  decide +kernel
def t197322 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197322_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,11,0,3,2] [12,9] [] t197322 = true := by
  decide +kernel
def t197321 : CertTree := (.conflictDup 1 3 7 10)
theorem t197321_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,11,12,3,2] [9] [] t197321 = true := by
  decide +kernel
def t197320 : CertTree := (.conflictDup 2 4 4 6)
theorem t197320_ok : checkTreeNode 11 72 13 [1,7,10,6,12,4,11,0,3,2] [9] [] t197320 = true := by
  decide +kernel
def t197319 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197319_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,11,0,3,2] [12,9] [] t197319 = true := by
  decide +kernel
def t197318 : CertTree := (.conflictDup 3 5 7 10)
theorem t197318_ok : checkTreeNode 11 72 13 [1,8,0,6,11,4,10,12,3,2] [7] [] t197318 = true := by
  decide +kernel
def t197317 : CertTree := (.conflictDup 0 3 3 6)
theorem t197317_ok : checkTreeNode 11 72 13 [1,8,12,6,11,4,10,0,3,2] [7] [] t197317 = true := by
  decide +kernel
def t197316 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197316_ok : checkTreeNode 11 72 13 [1,8,0,6,11,4,10,0,3,2] [12,7] [] t197316 = true := by
  decide +kernel
def t197315 : CertTree := (.conflictDup 2 4 7 10)
theorem t197315_ok : checkTreeNode 11 72 13 [1,8,11,6,0,4,10,12,3,2] [7] [] t197315 = true := by
  decide +kernel
def t197314 : CertTree := (.conflictDup 0 4 4 7)
theorem t197314_ok : checkTreeNode 11 72 13 [1,8,11,6,12,4,10,0,3,2] [7] [] t197314 = true := by
  decide +kernel
def t197313 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197313_ok : checkTreeNode 11 72 13 [1,8,11,6,0,4,10,0,3,2] [12,7] [] t197313 = true := by
  decide +kernel
def t197312 : CertTree := (.conflictDup 5 7 7 9)
theorem t197312_ok : checkTreeNode 11 72 13 [1,8,0,6,10,4,11,12,3,2] [7] [] t197312 = true := by
  decide +kernel
def t197311 : CertTree := (.conflictDup 1 3 3 6)
theorem t197311_ok : checkTreeNode 11 72 13 [1,8,12,6,10,4,11,0,3,2] [7] [] t197311 = true := by
  decide +kernel
def t197310 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197310_ok : checkTreeNode 11 72 13 [1,8,0,6,10,4,11,0,3,2] [12,7] [] t197310 = true := by
  decide +kernel
def t169122 : CertTree := (.conflictDup 3 6 6 10)
theorem t169122_ok : checkTreeNode 11 72 12 [1,0,8,6,11,4,9,7,3,2] [] [] t169122 = true := by
  decide +kernel
def t169121 : CertTree := (.conflictDup 0 2 7 10)
theorem t169121_ok : checkTreeNode 11 72 12 [1,11,8,6,0,4,9,7,3,2] [] [] t169121 = true := by
  decide +kernel
def t169120 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t169120_ok : checkTreeNode 11 72 12 [1,0,8,6,0,4,9,7,3,2] [11] [] t169120 = true := by
  decide +kernel
def t169119 : CertTree := (.conflictDup 2 5 6 10)
theorem t169119_ok : checkTreeNode 11 72 12 [1,0,8,6,9,4,11,7,3,2] [] [] t169119 = true := by
  decide +kernel
def t169118 : CertTree := (.conflictDup 0 2 7 10)
theorem t169118_ok : checkTreeNode 11 72 12 [1,11,8,6,9,4,0,7,3,2] [] [] t169118 = true := by
  decide +kernel
def t169117 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t169117_ok : checkTreeNode 11 72 12 [1,0,8,6,9,4,0,7,3,2] [11] [] t169117 = true := by
  decide +kernel
def t169116 : CertTree := (.advance 7 10 t197374)
theorem t169116_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,11,7,3,2] [] [] t169116 = true := by
  dsimp only [t169116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197374_ok]
  decide +kernel
def t169115 : CertTree := (.advance 7 10 t197373)
theorem t169115_ok : checkTreeNode 11 72 12 [1,8,0,6,11,4,0,7,3,2] [] [] t169115 = true := by
  dsimp only [t169115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197373_ok]
  decide +kernel
def t169114 : CertTree := (.advance 7 10 t197372)
theorem t169114_ok : checkTreeNode 11 72 12 [1,8,11,6,0,4,0,7,3,2] [] [] t169114 = true := by
  dsimp only [t169114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197372_ok]
  decide +kernel
def t169113 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t169113_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,0,7,3,2] [11] [] t169113 = true := by
  decide +kernel
def t169112 : CertTree := (.advance 4 6 t197371)
theorem t169112_ok : checkTreeNode 11 72 12 [1,9,0,6,8,4,7,0,3,2] [] [] t169112 = true := by
  dsimp only [t169112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197371_ok]
  decide +kernel
def t169111 : CertTree := (.branch false t197368 [(4,t197369),(7,t197370)])
theorem t169111_ok : checkTreeNode 11 72 12 [1,9,8,6,0,4,7,0,3,2] [] [] t169111 = true := by
  dsimp only [t169111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197368_ok,t197369_ok,t197370_ok]
  decide +kernel
def t169110 : CertTree := (.branch false t197365 [(2,t197366),(4,t197367)])
theorem t169110_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,7,10,3,2] [] [] t169110 = true := by
  dsimp only [t169110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197365_ok,t197366_ok,t197367_ok]
  decide +kernel
def t169109 : CertTree := (.branch false t197362 [(2,t197363),(7,t197364)])
theorem t169109_ok : checkTreeNode 11 72 12 [1,8,0,6,10,4,7,0,3,2] [] [] t169109 = true := by
  dsimp only [t169109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197362_ok,t197363_ok,t197364_ok]
  decide +kernel
def t169108 : CertTree := (.branch false t197359 [(4,t197360),(7,t197361)])
theorem t169108_ok : checkTreeNode 11 72 12 [1,8,10,6,0,4,7,0,3,2] [] [] t169108 = true := by
  dsimp only [t169108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197359_ok,t197360_ok,t197361_ok]
  decide +kernel
def t169107 : CertTree := (.advance 5 7 t197358)
theorem t169107_ok : checkTreeNode 11 72 12 [1,9,0,6,7,4,8,0,3,2] [] [] t169107 = true := by
  dsimp only [t169107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197358_ok]
  decide +kernel
def t169106 : CertTree := (.branch false t197355 [(2,t197356),(7,t197357)])
theorem t169106_ok : checkTreeNode 11 72 12 [1,8,0,6,7,4,10,0,3,2] [] [] t169106 = true := by
  dsimp only [t169106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197355_ok,t197356_ok,t197357_ok]
  decide +kernel
def t169105 : CertTree := (.branch false t197352 [(6,t197353),(7,t197354)])
theorem t169105_ok : checkTreeNode 11 72 12 [1,8,10,6,7,4,0,0,3,2] [] [] t169105 = true := by
  dsimp only [t169105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197352_ok,t197353_ok,t197354_ok]
  decide +kernel
def t169104 : CertTree := (.conflictDup 1 3 7 10)
theorem t169104_ok : checkTreeNode 11 72 12 [1,9,7,6,0,4,8,11,3,2] [] [] t169104 = true := by
  decide +kernel
def t169103 : CertTree := (.conflictDup 0 4 4 7)
theorem t169103_ok : checkTreeNode 11 72 12 [1,9,7,6,11,4,8,0,3,2] [] [] t169103 = true := by
  decide +kernel
def t169102 : CertTree := (.advance 5 7 t197351)
theorem t169102_ok : checkTreeNode 11 72 12 [1,9,7,6,0,4,8,0,3,2] [11] [] t169102 = true := by
  dsimp only [t169102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197351_ok]
  decide +kernel
def t169101 : CertTree := (.conflictDup 1 3 7 10)
theorem t169101_ok : checkTreeNode 11 72 12 [1,9,7,6,8,4,0,11,3,2] [] [] t169101 = true := by
  decide +kernel
def t169100 : CertTree := (.conflictDup 0 4 4 7)
theorem t169100_ok : checkTreeNode 11 72 12 [1,9,7,6,8,4,11,0,3,2] [] [] t169100 = true := by
  decide +kernel
def t169099 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t169099_ok : checkTreeNode 11 72 12 [1,9,7,6,8,4,0,0,3,2] [11] [] t169099 = true := by
  decide +kernel
def t169098 : CertTree := (.conflictDup 0 3 7 10)
theorem t169098_ok : checkTreeNode 11 72 12 [1,8,7,6,0,4,10,11,3,2] [] [] t169098 = true := by
  decide +kernel
def t169097 : CertTree := (.conflictDup 1 3 4 6)
theorem t169097_ok : checkTreeNode 11 72 12 [1,8,7,6,11,4,10,0,3,2] [] [] t169097 = true := by
  decide +kernel
def t169096 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t169096_ok : checkTreeNode 11 72 12 [1,8,7,6,0,4,10,0,3,2] [11] [] t169096 = true := by
  decide +kernel
def t169095 : CertTree := (.conflictDup 1 4 6 9)
theorem t169095_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,11,9,3,2] [] [] t169095 = true := by
  decide +kernel
def t169094 : CertTree := (.conflictDup 1 3 3 5)
theorem t169094_ok : checkTreeNode 11 72 12 [1,7,10,6,11,4,0,9,3,2] [] [] t169094 = true := by
  decide +kernel
def t169093 : CertTree := (.dual 10 [(1,p 0x1520e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t169093_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,0,9,3,2] [11] [] t169093 = true := by
  decide +kernel
def t169092 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t169092_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,11,9,3,2] [10] [] t169092 = true := by
  decide +kernel
def t169091 : CertTree := (.dual 10001 [(1667,p 0x1e39cc24318818c2),(3333,p 0x3c739818c6)] [])
theorem t169091_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,0,9,3,2] [10] [] t169091 = true := by
  decide +kernel
def t169090 : CertTree := (.dual 10 [(1,p 0x1520e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t169090_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,0,9,3,2] [10] [] t169090 = true := by
  decide +kernel
def t169089 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t169089_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,0,9,3,2] [11,10] [] t169089 = true := by
  decide +kernel
def t169088 : CertTree := (.conflictDup 3 5 7 10)
theorem t169088_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,9,11,3,2] [] [] t169088 = true := by
  decide +kernel
def t169087 : CertTree := (.branch false t197349 [(7,t197350)])
theorem t169087_ok : checkTreeNode 11 72 12 [1,7,11,6,10,4,9,0,3,2] [] [] t169087 = true := by
  dsimp only [t169087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197349_ok,t197350_ok]
  decide +kernel
def t169086 : CertTree := (.branch false t197346 [(2,t197347),(7,t197348)])
theorem t169086_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,9,0,3,2] [11] [] t169086 = true := by
  dsimp only [t169086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197346_ok,t197347_ok,t197348_ok]
  decide +kernel
def t169085 : CertTree := (.conflictDup 2 4 7 10)
theorem t169085_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,9,11,3,2] [] [] t169085 = true := by
  decide +kernel
def t169084 : CertTree := (.conflictDup 0 4 4 7)
theorem t169084_ok : checkTreeNode 11 72 12 [1,7,10,6,11,4,9,0,3,2] [] [] t169084 = true := by
  decide +kernel
def t169083 : CertTree := (.branch false t197343 [(4,t197344),(7,t197345)])
theorem t169083_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,9,0,3,2] [11] [] t169083 = true := by
  dsimp only [t169083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197343_ok,t197344_ok,t197345_ok]
  decide +kernel
def t169082 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t169082_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,9,11,3,2] [10] [] t169082 = true := by
  decide +kernel
def t169081 : CertTree := (.branch false t197340 [(2,t197341),(7,t197342)])
theorem t169081_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,9,0,3,2] [10] [] t169081 = true := by
  dsimp only [t169081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197340_ok,t197341_ok,t197342_ok]
  decide +kernel
def t169080 : CertTree := (.branch false t197337 [(4,t197338),(7,t197339)])
theorem t169080_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,9,0,3,2] [10] [] t169080 = true := by
  dsimp only [t169080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197337_ok,t197338_ok,t197339_ok]
  decide +kernel
def t169079 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169079_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,9,0,3,2] [11,10] [] t169079 = true := by
  decide +kernel
def t169078 : CertTree := (.conflictDup 5 7 7 9)
theorem t169078_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,10,11,3,2] [] [] t169078 = true := by
  decide +kernel
def t169077 : CertTree := (.conflictDup 0 3 3 6)
theorem t169077_ok : checkTreeNode 11 72 12 [1,7,11,6,9,4,10,0,3,2] [] [] t169077 = true := by
  decide +kernel
def t169076 : CertTree := (.branch false t197334 [(2,t197335),(7,t197336)])
theorem t169076_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,10,0,3,2] [11] [] t169076 = true := by
  dsimp only [t169076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197334_ok,t197335_ok,t197336_ok]
  decide +kernel
def t169075 : CertTree := (.conflictDup 2 4 7 10)
theorem t169075_ok : checkTreeNode 11 72 12 [1,7,10,6,9,4,0,11,3,2] [] [] t169075 = true := by
  decide +kernel
def t169074 : CertTree := (.conflictDup 3 5 5 7)
theorem t169074_ok : checkTreeNode 11 72 12 [1,7,10,6,9,4,11,0,3,2] [] [] t169074 = true := by
  decide +kernel
def t169073 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t169073_ok : checkTreeNode 11 72 12 [1,7,10,6,9,4,0,0,3,2] [11] [] t169073 = true := by
  decide +kernel
def t169072 : CertTree := (.dual 10001 [(1667,p 0x1e39cc24318818c2),(3333,p 0x3c739818c6)] [])
theorem t169072_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,0,11,3,2] [10] [] t169072 = true := by
  decide +kernel
def t169071 : CertTree := (.conflictDup 3 5 5 7)
theorem t169071_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,11,0,3,2] [10] [] t169071 = true := by
  decide +kernel
def t169070 : CertTree := (.conflictDup 0 3 3 6)
theorem t169070_ok : checkTreeNode 11 72 12 [1,7,11,6,9,4,0,0,3,2] [10] [] t169070 = true := by
  decide +kernel
def t169069 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169069_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,0,0,3,2] [11,10] [] t169069 = true := by
  decide +kernel
def t169068 : CertTree := (.conflictDup 1 3 7 10)
theorem t169068_ok : checkTreeNode 11 72 12 [1,7,9,6,0,4,10,11,3,2] [] [] t169068 = true := by
  decide +kernel
def t169067 : CertTree := (.conflictDup 2 4 4 6)
theorem t169067_ok : checkTreeNode 11 72 12 [1,7,9,6,11,4,10,0,3,2] [] [] t169067 = true := by
  decide +kernel
def t169066 : CertTree := (.branch false t197331 [(4,t197332),(7,t197333)])
theorem t169066_ok : checkTreeNode 11 72 12 [1,7,9,6,0,4,10,0,3,2] [11] [] t169066 = true := by
  dsimp only [t169066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197331_ok,t197332_ok,t197333_ok]
  decide +kernel
def t169065 : CertTree := (.conflictDup 1 3 7 10)
theorem t169065_ok : checkTreeNode 11 72 12 [1,7,9,6,0,4,0,11,3,2] [10] [] t169065 = true := by
  decide +kernel
def t169064 : CertTree := (.conflictDup 2 4 5 7)
theorem t169064_ok : checkTreeNode 11 72 12 [1,7,9,6,0,4,11,0,3,2] [10] [] t169064 = true := by
  decide +kernel
def t169063 : CertTree := (.conflictDup 2 4 4 6)
theorem t169063_ok : checkTreeNode 11 72 12 [1,7,9,6,11,4,0,0,3,2] [10] [] t169063 = true := by
  decide +kernel
def t169062 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t169062_ok : checkTreeNode 11 72 12 [1,7,9,6,0,4,0,0,3,2] [11,10] [] t169062 = true := by
  decide +kernel
def t169061 : CertTree := (.conflictDup 5 7 7 10)
theorem t169061_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,11,10,3,2] [9] [] t169061 = true := by
  decide +kernel
def t169060 : CertTree := (.conflictDup 4 6 7 10)
theorem t169060_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,0,10,3,2] [9] [] t169060 = true := by
  decide +kernel
def t169059 : CertTree := (.dual 10 [(1,p 0x1520e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t169059_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,0,10,3,2] [9] [] t169059 = true := by
  decide +kernel
def t169058 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t169058_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,0,10,3,2] [11,9] [] t169058 = true := by
  decide +kernel
def t169057 : CertTree := (.conflictDup 5 7 7 9)
theorem t169057_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,10,11,3,2] [9] [] t169057 = true := by
  decide +kernel
def t169056 : CertTree := (.branch false t197328 [(2,t197329),(7,t197330)])
theorem t169056_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,10,0,3,2] [9] [] t169056 = true := by
  dsimp only [t169056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197328_ok,t197329_ok,t197330_ok]
  decide +kernel
def t169055 : CertTree := (.branch false t197325 [(4,t197326),(7,t197327)])
theorem t169055_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,10,0,3,2] [9] [] t169055 = true := by
  dsimp only [t169055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197325_ok,t197326_ok,t197327_ok]
  decide +kernel
def t169054 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169054_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,10,0,3,2] [11,9] [] t169054 = true := by
  decide +kernel
def t169053 : CertTree := (.conflictDup 3 5 7 10)
theorem t169053_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,0,11,3,2] [9] [] t169053 = true := by
  decide +kernel
def t169052 : CertTree := (.branch false t197322 [(2,t197323),(7,t197324)])
theorem t169052_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,11,0,3,2] [9] [] t169052 = true := by
  dsimp only [t169052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197322_ok,t197323_ok,t197324_ok]
  decide +kernel
def t169051 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t169051_ok : checkTreeNode 11 72 12 [1,7,11,6,10,4,0,0,3,2] [9] [] t169051 = true := by
  decide +kernel
def t169050 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169050_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,0,0,3,2] [11,9] [] t169050 = true := by
  decide +kernel
def t169049 : CertTree := (.conflictDup 2 4 7 10)
theorem t169049_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,0,11,3,2] [9] [] t169049 = true := by
  decide +kernel
def t169048 : CertTree := (.branch false t197319 [(4,t197320),(7,t197321)])
theorem t169048_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,11,0,3,2] [9] [] t169048 = true := by
  dsimp only [t169048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197319_ok,t197320_ok,t197321_ok]
  decide +kernel
def t169047 : CertTree := (.conflictDup 1 3 3 5)
theorem t169047_ok : checkTreeNode 11 72 12 [1,7,10,6,11,4,0,0,3,2] [9] [] t169047 = true := by
  decide +kernel
def t169046 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t169046_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,0,0,3,2] [11,9] [] t169046 = true := by
  decide +kernel
def t169045 : CertTree := (.conflictDup 5 7 7 9)
theorem t169045_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,10,11,3,2] [7] [] t169045 = true := by
  decide +kernel
def t169044 : CertTree := (.branch false t197316 [(2,t197317),(7,t197318)])
theorem t169044_ok : checkTreeNode 11 72 12 [1,8,0,6,11,4,10,0,3,2] [7] [] t169044 = true := by
  dsimp only [t169044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197316_ok,t197317_ok,t197318_ok]
  decide +kernel
def t169043 : CertTree := (.branch false t197313 [(4,t197314),(7,t197315)])
theorem t169043_ok : checkTreeNode 11 72 12 [1,8,11,6,0,4,10,0,3,2] [7] [] t169043 = true := by
  dsimp only [t169043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197313_ok,t197314_ok,t197315_ok]
  decide +kernel
def t169042 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169042_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,10,0,3,2] [11,7] [] t169042 = true := by
  decide +kernel
def t169041 : CertTree := (.conflictDup 3 5 7 10)
theorem t169041_ok : checkTreeNode 11 72 12 [1,8,0,6,10,4,0,11,3,2] [7] [] t169041 = true := by
  decide +kernel
def t169040 : CertTree := (.branch false t197310 [(2,t197311),(7,t197312)])
theorem t169040_ok : checkTreeNode 11 72 12 [1,8,0,6,10,4,11,0,3,2] [7] [] t169040 = true := by
  dsimp only [t169040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197310_ok,t197311_ok,t197312_ok]
  decide +kernel
def t169039 : CertTree := (.conflictDup 0 3 3 6)
theorem t169039_ok : checkTreeNode 11 72 12 [1,8,11,6,10,4,0,0,3,2] [7] [] t169039 = true := by
  decide +kernel
def t169038 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169038_ok : checkTreeNode 11 72 12 [1,8,0,6,10,4,0,0,3,2] [11,7] [] t169038 = true := by
  decide +kernel
def t132444 : CertTree := (.branch false t169120 [(1,t169121),(4,t169122)])
theorem t132444_ok : checkTreeNode 11 72 11 [1,0,8,6,0,4,9,7,3,2] [] [] t132444 = true := by
  dsimp only [t132444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169120_ok,t169121_ok,t169122_ok]
  decide +kernel
def t132443 : CertTree := (.branch false t169117 [(1,t169118),(6,t169119)])
theorem t132443_ok : checkTreeNode 11 72 11 [1,0,8,6,9,4,0,7,3,2] [] [] t132443 = true := by
  dsimp only [t132443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169117_ok,t169118_ok,t169119_ok]
  decide +kernel
def t132442 : CertTree := (.branch false t169113 [(2,t169114),(4,t169115),(6,t169116)])
theorem t132442_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,0,7,3,2] [] [] t132442 = true := by
  dsimp only [t132442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169113_ok,t169114_ok,t169115_ok,t169116_ok]
  decide +kernel
def t132441 : CertTree := (.conflictDup 2 4 7 10)
theorem t132441_ok : checkTreeNode 11 72 11 [1,0,9,6,8,4,7,10,3,2] [] [] t132441 = true := by
  decide +kernel
def t132440 : CertTree := (.conflictDup 0 2 5 7)
theorem t132440_ok : checkTreeNode 11 72 11 [1,10,9,6,8,4,7,0,3,2] [] [] t132440 = true := by
  decide +kernel
def t132439 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132439_ok : checkTreeNode 11 72 11 [1,0,9,6,8,4,7,0,3,2] [10] [] t132439 = true := by
  decide +kernel
def t132438 : CertTree := (.advance 5 7 t169112)
theorem t132438_ok : checkTreeNode 11 72 11 [1,9,0,6,8,4,7,0,3,2] [] [] t132438 = true := by
  dsimp only [t132438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169112_ok]
  decide +kernel
def t132437 : CertTree := (.conflictDup 3 5 7 10)
theorem t132437_ok : checkTreeNode 11 72 11 [1,0,8,6,9,4,7,10,3,2] [] [] t132437 = true := by
  decide +kernel
def t132436 : CertTree := (.conflictDup 0 2 5 7)
theorem t132436_ok : checkTreeNode 11 72 11 [1,10,8,6,9,4,7,0,3,2] [] [] t132436 = true := by
  decide +kernel
def t132435 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132435_ok : checkTreeNode 11 72 11 [1,0,8,6,9,4,7,0,3,2] [10] [] t132435 = true := by
  decide +kernel
def t132434 : CertTree := (.advance 5 7 t169111)
theorem t132434_ok : checkTreeNode 11 72 11 [1,9,8,6,0,4,7,0,3,2] [] [] t132434 = true := by
  dsimp only [t132434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169111_ok]
  decide +kernel
def t132433 : CertTree := (.advance 5 7 t169110)
theorem t132433_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,7,10,3,2] [] [] t132433 = true := by
  dsimp only [t132433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169110_ok]
  decide +kernel
def t132432 : CertTree := (.advance 5 7 t169109)
theorem t132432_ok : checkTreeNode 11 72 11 [1,8,0,6,10,4,7,0,3,2] [] [] t132432 = true := by
  dsimp only [t132432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169109_ok]
  decide +kernel
def t132431 : CertTree := (.advance 5 7 t169108)
theorem t132431_ok : checkTreeNode 11 72 11 [1,8,10,6,0,4,7,0,3,2] [] [] t132431 = true := by
  dsimp only [t132431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169108_ok]
  decide +kernel
def t132430 : CertTree := (.dual 9 [(1,p 0x2a520e29061e39482c418820c2),(2,p 0x529418c6)] [])
theorem t132430_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,7,0,3,2] [10] [] t132430 = true := by
  decide +kernel
def t132429 : CertTree := (.conflictDup 2 4 7 10)
theorem t132429_ok : checkTreeNode 11 72 11 [1,0,9,6,7,4,8,10,3,2] [] [] t132429 = true := by
  decide +kernel
def t132428 : CertTree := (.conflictDup 1 3 4 7)
theorem t132428_ok : checkTreeNode 11 72 11 [1,10,9,6,7,4,8,0,3,2] [] [] t132428 = true := by
  decide +kernel
def t132427 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132427_ok : checkTreeNode 11 72 11 [1,0,9,6,7,4,8,0,3,2] [10] [] t132427 = true := by
  decide +kernel
def t132426 : CertTree := (.advance 4 6 t169107)
theorem t132426_ok : checkTreeNode 11 72 11 [1,9,0,6,7,4,8,0,3,2] [] [] t132426 = true := by
  dsimp only [t132426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169107_ok]
  decide +kernel
def t132425 : CertTree := (.conflictDup 3 5 7 9)
theorem t132425_ok : checkTreeNode 11 72 11 [1,8,0,6,7,4,0,10,3,2] [] [] t132425 = true := by
  decide +kernel
def t132424 : CertTree := (.advance 4 6 t169106)
theorem t132424_ok : checkTreeNode 11 72 11 [1,8,0,6,7,4,10,0,3,2] [] [] t132424 = true := by
  dsimp only [t132424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169106_ok]
  decide +kernel
def t132423 : CertTree := (.advance 4 6 t169105)
theorem t132423_ok : checkTreeNode 11 72 11 [1,8,10,6,7,4,0,0,3,2] [] [] t132423 = true := by
  dsimp only [t132423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169105_ok]
  decide +kernel
def t132422 : CertTree := (.dual 10000 [(1111,p 0xa9e39cc24318818c2),(2222,p 0x153c739818c6),(3334,p 0x739c18c6)] [])
theorem t132422_ok : checkTreeNode 11 72 11 [1,8,0,6,7,4,0,0,3,2] [10] [] t132422 = true := by
  decide +kernel
def t132421 : CertTree := (.branch false t169102 [(4,t169103),(7,t169104)])
theorem t132421_ok : checkTreeNode 11 72 11 [1,9,7,6,0,4,8,0,3,2] [] [] t132421 = true := by
  dsimp only [t132421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169102_ok,t169103_ok,t169104_ok]
  decide +kernel
def t132420 : CertTree := (.branch false t169099 [(6,t169100),(7,t169101)])
theorem t132420_ok : checkTreeNode 11 72 11 [1,9,7,6,8,4,0,0,3,2] [] [] t132420 = true := by
  dsimp only [t132420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169099_ok,t169100_ok,t169101_ok]
  decide +kernel
def t132419 : CertTree := (.conflictDup 1 3 7 10)
theorem t132419_ok : checkTreeNode 11 72 11 [1,8,7,6,0,4,0,10,3,2] [] [] t132419 = true := by
  decide +kernel
def t132418 : CertTree := (.branch false t169096 [(4,t169097),(7,t169098)])
theorem t132418_ok : checkTreeNode 11 72 11 [1,8,7,6,0,4,10,0,3,2] [] [] t132418 = true := by
  dsimp only [t132418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169096_ok,t169097_ok,t169098_ok]
  decide +kernel
def t132417 : CertTree := (.conflictDup 0 3 3 5)
theorem t132417_ok : checkTreeNode 11 72 11 [1,8,7,6,10,4,0,0,3,2] [] [] t132417 = true := by
  decide +kernel
def t132416 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t132416_ok : checkTreeNode 11 72 11 [1,8,7,6,0,4,0,0,3,2] [10] [] t132416 = true := by
  decide +kernel
def t132415 : CertTree := (.conflictDup 5 7 7 10)
theorem t132415_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,10,9,3,2] [] [] t132415 = true := by
  decide +kernel
def t132414 : CertTree := (.conflictDup 4 6 7 10)
theorem t132414_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,0,9,3,2] [] [] t132414 = true := by
  decide +kernel
def t132413 : CertTree := (.branch false t169093 [(4,t169094),(6,t169095)])
theorem t132413_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,0,9,3,2] [] [] t132413 = true := by
  dsimp only [t132413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169093_ok,t169094_ok,t169095_ok]
  decide +kernel
def t132412 : CertTree := (.branch false t169089 [(2,t169090),(4,t169091),(6,t169092)])
theorem t132412_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,9,3,2] [10] [] t132412 = true := by
  dsimp only [t132412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169089_ok,t169090_ok,t169091_ok,t169092_ok]
  decide +kernel
def t132411 : CertTree := (.conflictDup 5 7 7 9)
theorem t132411_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,9,10,3,2] [] [] t132411 = true := by
  decide +kernel
def t132410 : CertTree := (.branch false t169086 [(2,t169087),(7,t169088)])
theorem t132410_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,9,0,3,2] [] [] t132410 = true := by
  dsimp only [t132410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169086_ok,t169087_ok,t169088_ok]
  decide +kernel
def t132409 : CertTree := (.branch false t169083 [(4,t169084),(7,t169085)])
theorem t132409_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,9,0,3,2] [] [] t132409 = true := by
  dsimp only [t132409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169083_ok,t169084_ok,t169085_ok]
  decide +kernel
def t132408 : CertTree := (.branch false t169079 [(2,t169080),(4,t169081),(7,t169082)])
theorem t132408_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,9,0,3,2] [10] [] t132408 = true := by
  dsimp only [t132408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169079_ok,t169080_ok,t169081_ok,t169082_ok]
  decide +kernel
def t132407 : CertTree := (.conflictDup 3 5 7 10)
theorem t132407_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,0,10,3,2] [] [] t132407 = true := by
  decide +kernel
def t132406 : CertTree := (.branch false t169076 [(2,t169077),(7,t169078)])
theorem t132406_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,10,0,3,2] [] [] t132406 = true := by
  dsimp only [t132406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169076_ok,t169077_ok,t169078_ok]
  decide +kernel
def t132405 : CertTree := (.branch false t169073 [(6,t169074),(7,t169075)])
theorem t132405_ok : checkTreeNode 11 72 11 [1,7,10,6,9,4,0,0,3,2] [] [] t132405 = true := by
  dsimp only [t132405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169073_ok,t169074_ok,t169075_ok]
  decide +kernel
def t132404 : CertTree := (.branch false t169069 [(2,t169070),(6,t169071),(7,t169072)])
theorem t132404_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,0,0,3,2] [10] [] t132404 = true := by
  dsimp only [t132404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169069_ok,t169070_ok,t169071_ok,t169072_ok]
  decide +kernel
def t132403 : CertTree := (.conflictDup 2 4 7 10)
theorem t132403_ok : checkTreeNode 11 72 11 [1,7,9,6,0,4,0,10,3,2] [] [] t132403 = true := by
  decide +kernel
def t132402 : CertTree := (.branch false t169066 [(4,t169067),(7,t169068)])
theorem t132402_ok : checkTreeNode 11 72 11 [1,7,9,6,0,4,10,0,3,2] [] [] t132402 = true := by
  dsimp only [t132402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169066_ok,t169067_ok,t169068_ok]
  decide +kernel
def t132401 : CertTree := (.conflictDup 1 3 3 5)
theorem t132401_ok : checkTreeNode 11 72 11 [1,7,9,6,10,4,0,0,3,2] [] [] t132401 = true := by
  decide +kernel
def t132400 : CertTree := (.branch false t169062 [(4,t169063),(6,t169064),(7,t169065)])
theorem t132400_ok : checkTreeNode 11 72 11 [1,7,9,6,0,4,0,0,3,2] [10] [] t132400 = true := by
  dsimp only [t132400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169062_ok,t169063_ok,t169064_ok,t169065_ok]
  decide +kernel
def t132399 : CertTree := (.branch false t169058 [(2,t169059),(4,t169060),(6,t169061)])
theorem t132399_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,10,3,2] [9] [] t132399 = true := by
  dsimp only [t132399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169058_ok,t169059_ok,t169060_ok,t169061_ok]
  decide +kernel
def t132398 : CertTree := (.branch false t169054 [(2,t169055),(4,t169056),(7,t169057)])
theorem t132398_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,10,0,3,2] [9] [] t132398 = true := by
  dsimp only [t132398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169054_ok,t169055_ok,t169056_ok,t169057_ok]
  decide +kernel
def t132397 : CertTree := (.branch false t169050 [(2,t169051),(6,t169052),(7,t169053)])
theorem t132397_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,0,0,3,2] [9] [] t132397 = true := by
  dsimp only [t132397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169050_ok,t169051_ok,t169052_ok,t169053_ok]
  decide +kernel
def t132396 : CertTree := (.branch false t169046 [(4,t169047),(6,t169048),(7,t169049)])
theorem t132396_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,0,0,3,2] [9] [] t132396 = true := by
  dsimp only [t132396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169046_ok,t169047_ok,t169048_ok,t169049_ok]
  decide +kernel
def t132395 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132395_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,0,3,2] [10,9] [] t132395 = true := by
  decide +kernel
def t132394 : CertTree := (.dual 10000 [(571,p 0x1528e61e31482c418820c2),(1429,p 0x111ce61a314824318818c2),(286,p 0x1e39cc34529018c6)] [])
theorem t132394_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,0,10,3,2] [7] [] t132394 = true := by
  decide +kernel
def t132393 : CertTree := (.branch false t169042 [(2,t169043),(4,t169044),(7,t169045)])
theorem t132393_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,10,0,3,2] [7] [] t132393 = true := by
  dsimp only [t132393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169042_ok,t169043_ok,t169044_ok,t169045_ok]
  decide +kernel
def t132392 : CertTree := (.branch false t169038 [(2,t169039),(6,t169040),(7,t169041)])
theorem t132392_ok : checkTreeNode 11 72 11 [1,8,0,6,10,4,0,0,3,2] [7] [] t132392 = true := by
  dsimp only [t132392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169038_ok,t169039_ok,t169040_ok,t169041_ok]
  decide +kernel
def t132391 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t132391_ok : checkTreeNode 11 72 11 [1,8,10,6,0,4,0,0,3,2] [7] [] t132391 = true := by
  decide +kernel
def t132390 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132390_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,0,0,3,2] [10,7] [] t132390 = true := by
  decide +kernel
def t92716 : CertTree := (.advance 7 9 t132444)
theorem t92716_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,9,7,3,2] [] [] t92716 = true := by
  dsimp only [t92716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132444_ok]
  decide +kernel
def t92715 : CertTree := (.advance 7 9 t132443)
theorem t92715_ok : checkTreeNode 11 72 10 [1,0,8,6,9,4,0,7,3,2] [] [] t92715 = true := by
  dsimp only [t92715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132443_ok]
  decide +kernel
def t92714 : CertTree := (.conflictDup 0 2 7 9)
theorem t92714_ok : checkTreeNode 11 72 10 [1,9,8,6,0,4,0,7,3,2] [] [] t92714 = true := by
  decide +kernel
def t92713 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t92713_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,0,7,3,2] [9] [] t92713 = true := by
  decide +kernel
def t92712 : CertTree := (.advance 7 9 t132442)
theorem t92712_ok : checkTreeNode 11 72 10 [1,8,0,6,0,4,0,7,3,2] [] [] t92712 = true := by
  dsimp only [t92712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132442_ok]
  decide +kernel
def t92711 : CertTree := (.conflictDup 3 5 7 10)
theorem t92711_ok : checkTreeNode 11 72 10 [1,0,0,6,8,4,7,9,3,2] [] [] t92711 = true := by
  decide +kernel
def t92710 : CertTree := (.branch false t132439 [(1,t132440),(7,t132441)])
theorem t92710_ok : checkTreeNode 11 72 10 [1,0,9,6,8,4,7,0,3,2] [] [] t92710 = true := by
  dsimp only [t92710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132439_ok,t132440_ok,t132441_ok]
  decide +kernel
def t92709 : CertTree := (.advance 0 2 t132438)
theorem t92709_ok : checkTreeNode 11 72 10 [1,9,0,6,8,4,7,0,3,2] [] [] t92709 = true := by
  dsimp only [t92709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132438_ok]
  decide +kernel
def t92708 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92708_ok : checkTreeNode 11 72 10 [1,0,0,6,8,4,7,0,3,2] [9] [] t92708 = true := by
  decide +kernel
def t92707 : CertTree := (.conflictDup 2 4 7 10)
theorem t92707_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,7,9,3,2] [] [] t92707 = true := by
  decide +kernel
def t92706 : CertTree := (.branch false t132435 [(1,t132436),(7,t132437)])
theorem t92706_ok : checkTreeNode 11 72 10 [1,0,8,6,9,4,7,0,3,2] [] [] t92706 = true := by
  dsimp only [t92706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132435_ok,t132436_ok,t132437_ok]
  decide +kernel
def t92705 : CertTree := (.advance 0 2 t132434)
theorem t92705_ok : checkTreeNode 11 72 10 [1,9,8,6,0,4,7,0,3,2] [] [] t92705 = true := by
  dsimp only [t92705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132434_ok]
  decide +kernel
def t92704 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92704_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,7,0,3,2] [9] [] t92704 = true := by
  decide +kernel
def t92703 : CertTree := (.branch false t132430 [(2,t132431),(4,t132432),(7,t132433)])
theorem t92703_ok : checkTreeNode 11 72 10 [1,8,0,6,0,4,7,0,3,2] [] [] t92703 = true := by
  dsimp only [t92703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132430_ok,t132431_ok,t132432_ok,t132433_ok]
  decide +kernel
def t92702 : CertTree := (.conflictDup 5 7 7 9)
theorem t92702_ok : checkTreeNode 11 72 10 [1,0,0,6,7,4,8,9,3,2] [] [] t92702 = true := by
  decide +kernel
def t92701 : CertTree := (.branch false t132427 [(1,t132428),(7,t132429)])
theorem t92701_ok : checkTreeNode 11 72 10 [1,0,9,6,7,4,8,0,3,2] [] [] t92701 = true := by
  dsimp only [t92701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132427_ok,t132428_ok,t132429_ok]
  decide +kernel
def t92700 : CertTree := (.advance 0 2 t132426)
theorem t92700_ok : checkTreeNode 11 72 10 [1,9,0,6,7,4,8,0,3,2] [] [] t92700 = true := by
  dsimp only [t92700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132426_ok]
  decide +kernel
def t92699 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92699_ok : checkTreeNode 11 72 10 [1,0,0,6,7,4,8,0,3,2] [9] [] t92699 = true := by
  decide +kernel
def t92698 : CertTree := (.conflictDup 2 4 7 10)
theorem t92698_ok : checkTreeNode 11 72 10 [1,0,8,6,7,4,0,9,3,2] [] [] t92698 = true := by
  decide +kernel
def t92697 : CertTree := (.conflictDup 3 5 5 7)
theorem t92697_ok : checkTreeNode 11 72 10 [1,0,8,6,7,4,9,0,3,2] [] [] t92697 = true := by
  decide +kernel
def t92696 : CertTree := (.conflictDup 1 3 3 6)
theorem t92696_ok : checkTreeNode 11 72 10 [1,9,8,6,7,4,0,0,3,2] [] [] t92696 = true := by
  decide +kernel
def t92695 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92695_ok : checkTreeNode 11 72 10 [1,0,8,6,7,4,0,0,3,2] [9] [] t92695 = true := by
  decide +kernel
def t92694 : CertTree := (.branch false t132422 [(2,t132423),(6,t132424),(7,t132425)])
theorem t92694_ok : checkTreeNode 11 72 10 [1,8,0,6,7,4,0,0,3,2] [] [] t92694 = true := by
  dsimp only [t92694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132422_ok,t132423_ok,t132424_ok,t132425_ok]
  decide +kernel
def t92693 : CertTree := (.conflictDup 5 7 7 9)
theorem t92693_ok : checkTreeNode 11 72 10 [1,0,7,6,0,4,8,9,3,2] [] [] t92693 = true := by
  decide +kernel
def t92692 : CertTree := (.conflictDup 2 4 4 6)
theorem t92692_ok : checkTreeNode 11 72 10 [1,0,7,6,9,4,8,0,3,2] [] [] t92692 = true := by
  decide +kernel
def t92691 : CertTree := (.advance 0 2 t132421)
theorem t92691_ok : checkTreeNode 11 72 10 [1,9,7,6,0,4,8,0,3,2] [] [] t92691 = true := by
  dsimp only [t92691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132421_ok]
  decide +kernel
def t92690 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92690_ok : checkTreeNode 11 72 10 [1,0,7,6,0,4,8,0,3,2] [9] [] t92690 = true := by
  decide +kernel
def t92689 : CertTree := (.conflictDup 3 5 7 10)
theorem t92689_ok : checkTreeNode 11 72 10 [1,0,7,6,8,4,0,9,3,2] [] [] t92689 = true := by
  decide +kernel
def t92688 : CertTree := (.conflictDup 2 4 5 7)
theorem t92688_ok : checkTreeNode 11 72 10 [1,0,7,6,8,4,9,0,3,2] [] [] t92688 = true := by
  decide +kernel
def t92687 : CertTree := (.advance 0 2 t132420)
theorem t92687_ok : checkTreeNode 11 72 10 [1,9,7,6,8,4,0,0,3,2] [] [] t92687 = true := by
  dsimp only [t92687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132420_ok]
  decide +kernel
def t92686 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92686_ok : checkTreeNode 11 72 10 [1,0,7,6,8,4,0,0,3,2] [9] [] t92686 = true := by
  decide +kernel
def t92685 : CertTree := (.branch false t132416 [(4,t132417),(6,t132418),(7,t132419)])
theorem t92685_ok : checkTreeNode 11 72 10 [1,8,7,6,0,4,0,0,3,2] [] [] t92685 = true := by
  dsimp only [t92685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132416_ok,t132417_ok,t132418_ok,t132419_ok]
  decide +kernel
def t92684 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t92684_ok : checkTreeNode 11 72 10 [1,0,7,6,0,4,0,9,3,2] [8] [] t92684 = true := by
  decide +kernel
def t92683 : CertTree := (.conflictDup 2 4 5 7)
theorem t92683_ok : checkTreeNode 11 72 10 [1,0,7,6,0,4,9,0,3,2] [8] [] t92683 = true := by
  decide +kernel
def t92682 : CertTree := (.conflictDup 2 4 4 6)
theorem t92682_ok : checkTreeNode 11 72 10 [1,0,7,6,9,4,0,0,3,2] [8] [] t92682 = true := by
  decide +kernel
def t92681 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t92681_ok : checkTreeNode 11 72 10 [1,9,7,6,0,4,0,0,3,2] [8] [] t92681 = true := by
  decide +kernel
def t92680 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t92680_ok : checkTreeNode 11 72 10 [1,0,7,6,0,4,0,0,3,2] [9,8] [] t92680 = true := by
  decide +kernel
def t92679 : CertTree := (.branch false t132412 [(2,t132413),(4,t132414),(6,t132415)])
theorem t92679_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,9,3,2] [] [] t92679 = true := by
  dsimp only [t92679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132412_ok,t132413_ok,t132414_ok,t132415_ok]
  decide +kernel
def t92678 : CertTree := (.branch false t132408 [(2,t132409),(4,t132410),(7,t132411)])
theorem t92678_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,9,0,3,2] [] [] t92678 = true := by
  dsimp only [t92678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132408_ok,t132409_ok,t132410_ok,t132411_ok]
  decide +kernel
def t92677 : CertTree := (.branch false t132404 [(2,t132405),(6,t132406),(7,t132407)])
theorem t92677_ok : checkTreeNode 11 72 10 [1,7,0,6,9,4,0,0,3,2] [] [] t92677 = true := by
  dsimp only [t92677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132404_ok,t132405_ok,t132406_ok,t132407_ok]
  decide +kernel
def t92676 : CertTree := (.branch false t132400 [(4,t132401),(6,t132402),(7,t132403)])
theorem t92676_ok : checkTreeNode 11 72 10 [1,7,9,6,0,4,0,0,3,2] [] [] t92676 = true := by
  dsimp only [t92676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132400_ok,t132401_ok,t132402_ok,t132403_ok]
  decide +kernel
def t92675 : CertTree := (.branch false t132395 [(2,t132396),(4,t132397),(6,t132398),(7,t132399)])
theorem t92675_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,0,3,2] [9] [] t92675 = true := by
  dsimp only [t92675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132395_ok,t132396_ok,t132397_ok,t132398_ok,t132399_ok]
  decide +kernel
def t92674 : CertTree := (.branch false t132390 [(2,t132391),(4,t132392),(6,t132393),(7,t132394)])
theorem t92674_ok : checkTreeNode 11 72 10 [1,8,0,6,0,4,0,0,3,2] [7] [] t92674 = true := by
  dsimp only [t92674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132390_ok,t132391_ok,t132392_ok,t132393_ok,t132394_ok]
  decide +kernel
def t56068 : CertTree := (.conflictDup 5 7 7 10)
theorem t56068_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,8,7,3,2] [] [] t56068 = true := by
  decide +kernel
def t56067 : CertTree := (.conflictDup 4 6 7 10)
theorem t56067_ok : checkTreeNode 11 72 9 [1,0,0,6,8,4,0,7,3,2] [] [] t56067 = true := by
  decide +kernel
def t56066 : CertTree := (.branch false t92713 [(1,t92714),(4,t92715),(6,t92716)])
theorem t56066_ok : checkTreeNode 11 72 9 [1,0,8,6,0,4,0,7,3,2] [] [] t56066 = true := by
  dsimp only [t56066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92713_ok,t92714_ok,t92715_ok,t92716_ok]
  decide +kernel
def t56065 : CertTree := (.advance 0 2 t92712)
theorem t56065_ok : checkTreeNode 11 72 9 [1,8,0,6,0,4,0,7,3,2] [] [] t56065 = true := by
  dsimp only [t56065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92712_ok]
  decide +kernel
def t56064 : CertTree := (.dual 8 [(1,p 0x2a41cc3c62905922082),(1,p 0xe738629438a1082)] [])
theorem t56064_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,7,3,2] [8] [] t56064 = true := by
  decide +kernel
def t56063 : CertTree := (.conflictDup 5 7 7 9)
theorem t56063_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,7,8,3,2] [] [] t56063 = true := by
  decide +kernel
def t56062 : CertTree := (.branch false t92708 [(1,t92709),(2,t92710),(7,t92711)])
theorem t56062_ok : checkTreeNode 11 72 9 [1,0,0,6,8,4,7,0,3,2] [] [] t56062 = true := by
  dsimp only [t56062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92708_ok,t92709_ok,t92710_ok,t92711_ok]
  decide +kernel
def t56061 : CertTree := (.branch false t92704 [(1,t92705),(4,t92706),(7,t92707)])
theorem t56061_ok : checkTreeNode 11 72 9 [1,0,8,6,0,4,7,0,3,2] [] [] t56061 = true := by
  dsimp only [t56061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92704_ok,t92705_ok,t92706_ok,t92707_ok]
  decide +kernel
def t56060 : CertTree := (.advance 0 2 t92703)
theorem t56060_ok : checkTreeNode 11 72 9 [1,8,0,6,0,4,7,0,3,2] [] [] t56060 = true := by
  dsimp only [t56060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92703_ok]
  decide +kernel
def t56059 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906922082),(1,p 0x529438a1082)] [])
theorem t56059_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,7,0,3,2] [8] [] t56059 = true := by
  decide +kernel
def t56058 : CertTree := (.conflictDup 3 5 7 10)
theorem t56058_ok : checkTreeNode 11 72 9 [1,0,0,6,7,4,0,8,3,2] [] [] t56058 = true := by
  decide +kernel
def t56057 : CertTree := (.branch false t92699 [(1,t92700),(2,t92701),(7,t92702)])
theorem t56057_ok : checkTreeNode 11 72 9 [1,0,0,6,7,4,8,0,3,2] [] [] t56057 = true := by
  dsimp only [t56057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92699_ok,t92700_ok,t92701_ok,t92702_ok]
  decide +kernel
def t56056 : CertTree := (.branch false t92695 [(1,t92696),(6,t92697),(7,t92698)])
theorem t56056_ok : checkTreeNode 11 72 9 [1,0,8,6,7,4,0,0,3,2] [] [] t56056 = true := by
  dsimp only [t56056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92695_ok,t92696_ok,t92697_ok,t92698_ok]
  decide +kernel
def t56055 : CertTree := (.advance 0 2 t92694)
theorem t56055_ok : checkTreeNode 11 72 9 [1,8,0,6,7,4,0,0,3,2] [] [] t56055 = true := by
  dsimp only [t56055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92694_ok]
  decide +kernel
def t56054 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t56054_ok : checkTreeNode 11 72 9 [1,0,0,6,7,4,0,0,3,2] [8] [] t56054 = true := by
  decide +kernel
def t56053 : CertTree := (.conflictDup 2 4 7 10)
theorem t56053_ok : checkTreeNode 11 72 9 [1,0,7,6,0,4,0,8,3,2] [] [] t56053 = true := by
  decide +kernel
def t56052 : CertTree := (.branch false t92690 [(1,t92691),(4,t92692),(7,t92693)])
theorem t56052_ok : checkTreeNode 11 72 9 [1,0,7,6,0,4,8,0,3,2] [] [] t56052 = true := by
  dsimp only [t56052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92690_ok,t92691_ok,t92692_ok,t92693_ok]
  decide +kernel
def t56051 : CertTree := (.branch false t92686 [(1,t92687),(6,t92688),(7,t92689)])
theorem t56051_ok : checkTreeNode 11 72 9 [1,0,7,6,8,4,0,0,3,2] [] [] t56051 = true := by
  dsimp only [t56051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92686_ok,t92687_ok,t92688_ok,t92689_ok]
  decide +kernel
def t56050 : CertTree := (.advance 0 2 t92685)
theorem t56050_ok : checkTreeNode 11 72 9 [1,8,7,6,0,4,0,0,3,2] [] [] t56050 = true := by
  dsimp only [t56050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92685_ok]
  decide +kernel
def t56049 : CertTree := (.branch false t92680 [(1,t92681),(4,t92682),(6,t92683),(7,t92684)])
theorem t56049_ok : checkTreeNode 11 72 9 [1,0,7,6,0,4,0,0,3,2] [8] [] t56049 = true := by
  dsimp only [t56049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92680_ok,t92681_ok,t92682_ok,t92683_ok,t92684_ok]
  decide +kernel
def t56048 : CertTree := (.branch false t92675 [(2,t92676),(4,t92677),(6,t92678),(7,t92679)])
theorem t56048_ok : checkTreeNode 11 72 9 [1,7,0,6,0,4,0,0,3,2] [] [] t56048 = true := by
  dsimp only [t56048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92675_ok,t92676_ok,t92677_ok,t92678_ok,t92679_ok]
  decide +kernel
def t56047 : CertTree := (.dual 10000 [(909,p 0x2a51cc3c62906922082),(455,p 0x1e39cc34629048e1882),(454,p 0x1e39cc34629048a1082)] [])
theorem t56047_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,8,3,2] [7] [] t56047 = true := by
  decide +kernel
def t56046 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906922082),(1,p 0x529438a1082)] [])
theorem t56046_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,8,0,3,2] [7] [] t56046 = true := by
  decide +kernel
def t56045 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t56045_ok : checkTreeNode 11 72 9 [1,0,0,6,8,4,0,0,3,2] [7] [] t56045 = true := by
  decide +kernel
def t56044 : CertTree := (.dual 10000 [(714,p 0x55528e61e394818a3122082),(238,p 0x2a78e730d18a40e1882),(953,p 0x2a78e730d14a40e1882),(476,p 0x39ce14a50a1082)] [])
theorem t56044_ok : checkTreeNode 11 72 9 [1,0,8,6,0,4,0,0,3,2] [7] [] t56044 = true := by
  decide +kernel
def t56043 : CertTree := (.advance 0 2 t92674)
theorem t56043_ok : checkTreeNode 11 72 9 [1,8,0,6,0,4,0,0,3,2] [7] [] t56043 = true := by
  dsimp only [t56043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92674_ok]
  decide +kernel
def t56042 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56042_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,0,3,2] [8,7] [] t56042 = true := by
  decide +kernel
def t28920 : CertTree := (.branch false t56064 [(1,t56065),(2,t56066),(4,t56067),(6,t56068)])
theorem t28920_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,7,3,2] [] [] t28920 = true := by
  dsimp only [t28920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56064_ok,t56065_ok,t56066_ok,t56067_ok,t56068_ok]
  decide +kernel
def t28919 : CertTree := (.branch false t56059 [(1,t56060),(2,t56061),(4,t56062),(7,t56063)])
theorem t28919_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,7,0,3,2] [] [] t28919 = true := by
  dsimp only [t28919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56059_ok,t56060_ok,t56061_ok,t56062_ok,t56063_ok]
  decide +kernel
def t28918 : CertTree := (.branch false t56054 [(1,t56055),(2,t56056),(6,t56057),(7,t56058)])
theorem t28918_ok : checkTreeNode 11 72 8 [1,0,0,6,7,4,0,0,3,2] [] [] t28918 = true := by
  dsimp only [t28918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56054_ok,t56055_ok,t56056_ok,t56057_ok,t56058_ok]
  decide +kernel
def t28917 : CertTree := (.branch false t56049 [(1,t56050),(4,t56051),(6,t56052),(7,t56053)])
theorem t28917_ok : checkTreeNode 11 72 8 [1,0,7,6,0,4,0,0,3,2] [] [] t28917 = true := by
  dsimp only [t28917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56049_ok,t56050_ok,t56051_ok,t56052_ok,t56053_ok]
  decide +kernel
def t28916 : CertTree := (.advance 0 2 t56048)
theorem t28916_ok : checkTreeNode 11 72 8 [1,7,0,6,0,4,0,0,3,2] [] [] t28916 = true := by
  dsimp only [t28916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56048_ok]
  decide +kernel
def t28915 : CertTree := (.branch false t56042 [(1,t56043),(2,t56044),(4,t56045),(6,t56046),(7,t56047)])
theorem t28915_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,0,3,2] [7] [] t28915 = true := by
  dsimp only [t28915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56042_ok,t56043_ok,t56044_ok,t56045_ok,t56046_ok,t56047_ok]
  decide +kernel
def t12070 : CertTree := (.branch false t28915 [(1,t28916),(2,t28917),(4,t28918),(6,t28919),(7,t28920)])
theorem t12070_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,0,0,3,2] [] [] t12070 = true := by
  dsimp only [t12070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28915_ok,t28916_ok,t28917_ok,t28918_ok,t28919_ok,t28920_ok]
  decide +kernel
end Pure11L72
