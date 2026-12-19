import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230533 : CertTree := (.conflictDup 2 4 5 8)
theorem t230533_ok : checkTreeNode 11 72 19 [2,5,18,1,13,10,6,3,8,4] [] [] t230533 = true := by
  decide +kernel
def t230532 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230532_ok : checkTreeNode 11 72 19 [2,5,0,1,13,10,6,3,8,4] [18] [] t230532 = true := by
  decide +kernel
def t230248 : CertTree := (.branch false t230532 [(2,t230533)])
theorem t230248_ok : checkTreeNode 11 72 18 [2,5,0,1,13,10,6,3,8,4] [] [] t230248 = true := by
  dsimp only [t230248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230532_ok,t230533_ok]
  decide +kernel
def t229642 : CertTree := (.conflictDup 0 3 6 10)
theorem t229642_ok : checkTreeNode 11 72 17 [2,7,16,1,5,14,10,3,8,4] [] [] t229642 = true := by
  decide +kernel
def t229641 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229641_ok : checkTreeNode 11 72 17 [2,7,0,1,5,14,10,3,8,4] [16] [] t229641 = true := by
  decide +kernel
def t229640 : CertTree := (.advance 6 9 t230248)
theorem t229640_ok : checkTreeNode 11 72 17 [2,5,0,1,13,10,6,3,8,4] [] [] t229640 = true := by
  dsimp only [t229640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230248_ok]
  decide +kernel
def t228096 : CertTree := (.branch false t229641 [(2,t229642)])
theorem t228096_ok : checkTreeNode 11 72 16 [2,7,0,1,5,14,10,3,8,4] [] [] t228096 = true := by
  dsimp only [t228096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229641_ok,t229642_ok]
  decide +kernel
def t228095 : CertTree := (.conflictDup 2 5 6 10)
theorem t228095_ok : checkTreeNode 11 72 16 [2,5,15,1,11,8,14,3,6,4] [] [] t228095 = true := by
  decide +kernel
def t228094 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228094_ok : checkTreeNode 11 72 16 [2,5,0,1,11,8,14,3,6,4] [15] [] t228094 = true := by
  decide +kernel
def t228093 : CertTree := (.advance 5 7 t229640)
theorem t228093_ok : checkTreeNode 11 72 16 [2,5,0,1,13,10,6,3,8,4] [] [] t228093 = true := by
  dsimp only [t228093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229640_ok]
  decide +kernel
def t225051 : CertTree := (.advance 7 10 t228096)
theorem t225051_ok : checkTreeNode 11 72 15 [2,7,0,1,5,14,10,3,8,4] [] [] t225051 = true := by
  dsimp only [t225051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228096_ok]
  decide +kernel
def t225050 : CertTree := (.conflictDup 2 4 7 10)
theorem t225050_ok : checkTreeNode 11 72 15 [2,7,14,1,5,0,10,3,8,4] [] [] t225050 = true := by
  decide +kernel
def t225049 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225049_ok : checkTreeNode 11 72 15 [2,7,0,1,5,0,10,3,8,4] [14] [] t225049 = true := by
  decide +kernel
def t225048 : CertTree := (.branch false t228094 [(2,t228095)])
theorem t225048_ok : checkTreeNode 11 72 15 [2,5,0,1,11,8,14,3,6,4] [] [] t225048 = true := by
  dsimp only [t225048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228094_ok,t228095_ok]
  decide +kernel
def t225047 : CertTree := (.conflictDup 1 3 4 6)
theorem t225047_ok : checkTreeNode 11 72 15 [2,5,14,1,11,8,0,3,6,4] [] [] t225047 = true := by
  decide +kernel
def t225046 : CertTree := (.dual 10004 [(78,p 0xa94730939449c834618828c2),(310,p 0x54939839ca2c418820c2),(620,p 0x2a49cc2c418820c2),(310,p 0x2a41cc2c418820c2),(232,p 0x739c20c6)] [])
theorem t225046_ok : checkTreeNode 11 72 15 [2,5,0,1,11,8,0,3,6,4] [14] [] t225046 = true := by
  decide +kernel
def t225045 : CertTree := (.advance 7 10 t228093)
theorem t225045_ok : checkTreeNode 11 72 15 [2,5,0,1,13,10,6,3,8,4] [] [] t225045 = true := by
  dsimp only [t225045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228093_ok]
  decide +kernel
def t218350 : CertTree := (.branch false t225049 [(2,t225050),(5,t225051)])
theorem t218350_ok : checkTreeNode 11 72 14 [2,7,0,1,5,0,10,3,8,4] [] [] t218350 = true := by
  dsimp only [t218350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225049_ok,t225050_ok,t225051_ok]
  decide +kernel
def t218349 : CertTree := (.branch false t225046 [(2,t225047),(6,t225048)])
theorem t218349_ok : checkTreeNode 11 72 14 [2,5,0,1,11,8,0,3,6,4] [] [] t218349 = true := by
  dsimp only [t218349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225046_ok,t225047_ok,t225048_ok]
  decide +kernel
def t218348 : CertTree := (.advance 3 5 t225045)
theorem t218348_ok : checkTreeNode 11 72 14 [2,5,0,1,13,10,6,3,8,4] [] [] t218348 = true := by
  dsimp only [t218348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225045_ok]
  decide +kernel
def t218347 : CertTree := (.conflictDup 0 4 6 10)
theorem t218347_ok : checkTreeNode 11 72 14 [2,5,13,1,0,10,6,3,8,4] [] [] t218347 = true := by
  decide +kernel
def t218346 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t218346_ok : checkTreeNode 11 72 14 [2,5,0,1,0,10,6,3,8,4] [13] [] t218346 = true := by
  decide +kernel
def t218345 : CertTree := (.conflictDup 5 7 7 10)
theorem t218345_ok : checkTreeNode 11 72 14 [2,6,0,1,10,13,4,3,9,5] [] [] t218345 = true := by
  decide +kernel
def t218344 : CertTree := (.conflictDup 2 4 8 10)
theorem t218344_ok : checkTreeNode 11 72 14 [2,6,13,1,10,0,4,3,9,5] [] [] t218344 = true := by
  decide +kernel
def t218343 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218343_ok : checkTreeNode 11 72 14 [2,6,0,1,10,0,4,3,9,5] [13] [] t218343 = true := by
  decide +kernel
def t204127 : CertTree := (.advance 6 8 t218350)
theorem t204127_ok : checkTreeNode 11 72 13 [2,7,0,1,5,0,10,3,8,4] [] [] t204127 = true := by
  dsimp only [t204127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218350_ok]
  decide +kernel
def t204126 : CertTree := (.conflictDup 3 5 7 10)
theorem t204126_ok : checkTreeNode 11 72 13 [2,5,0,1,12,8,11,3,6,4] [] [] t204126 = true := by
  decide +kernel
def t204125 : CertTree := (.conflictDup 2 4 7 10)
theorem t204125_ok : checkTreeNode 11 72 13 [2,5,12,1,0,8,11,3,6,4] [] [] t204125 = true := by
  decide +kernel
def t204124 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204124_ok : checkTreeNode 11 72 13 [2,5,0,1,0,8,11,3,6,4] [12] [] t204124 = true := by
  decide +kernel
def t204123 : CertTree := (.advance 7 10 t218349)
theorem t204123_ok : checkTreeNode 11 72 13 [2,5,0,1,11,8,0,3,6,4] [] [] t204123 = true := by
  dsimp only [t204123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218349_ok]
  decide +kernel
def t204122 : CertTree := (.branch false t218346 [(2,t218347),(4,t218348)])
theorem t204122_ok : checkTreeNode 11 72 13 [2,5,0,1,0,10,6,3,8,4] [] [] t204122 = true := by
  dsimp only [t204122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218346_ok,t218347_ok,t218348_ok]
  decide +kernel
def t204121 : CertTree := (.branch false t218343 [(2,t218344),(5,t218345)])
theorem t204121_ok : checkTreeNode 11 72 13 [2,6,0,1,10,0,4,3,9,5] [] [] t204121 = true := by
  dsimp only [t204121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218343_ok,t218344_ok,t218345_ok]
  decide +kernel
def t178521 : CertTree := (.advance 8 10 t204127)
theorem t178521_ok : checkTreeNode 11 72 12 [2,7,0,1,5,0,10,3,8,4] [] [] t178521 = true := by
  dsimp only [t178521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204127_ok]
  decide +kernel
def t178520 : CertTree := (.branch false t204124 [(2,t204125),(4,t204126)])
theorem t178520_ok : checkTreeNode 11 72 12 [2,5,0,1,0,8,11,3,6,4] [] [] t178520 = true := by
  dsimp only [t178520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204124_ok,t204125_ok,t204126_ok]
  decide +kernel
def t178519 : CertTree := (.advance 3 5 t204123)
theorem t178519_ok : checkTreeNode 11 72 12 [2,5,0,1,11,8,0,3,6,4] [] [] t178519 = true := by
  dsimp only [t178519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204123_ok]
  decide +kernel
def t178518 : CertTree := (.dual 10000 [(455,p 0x1524e61a3148),(681,p 0x1320e61a3148),(1591,p 0x20e71a2948),(228,p 0x739c314a),(227,p 0x294a)] [])
theorem t178518_ok : checkTreeNode 11 72 12 [2,5,11,1,0,8,0,3,6,4] [] [] t178518 = true := by
  decide +kernel
def t178517 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t178517_ok : checkTreeNode 11 72 12 [2,5,0,1,0,8,0,3,6,4] [11] [] t178517 = true := by
  decide +kernel
def t178516 : CertTree := (.advance 8 10 t204122)
theorem t178516_ok : checkTreeNode 11 72 12 [2,5,0,1,0,10,6,3,8,4] [] [] t178516 = true := by
  dsimp only [t178516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204122_ok]
  decide +kernel
def t178515 : CertTree := (.dual 4 [(1,p 0xd18a41220c4)] [])
theorem t178515_ok : checkTreeNode 11 72 12 [2,8,0,1,0,6,11,3,4,5] [] [] t178515 = true := by
  decide +kernel
def t178514 : CertTree := (.conflictDup 3 5 7 10)
theorem t178514_ok : checkTreeNode 11 72 12 [2,8,0,1,11,6,0,3,4,5] [] [] t178514 = true := by
  decide +kernel
def t178513 : CertTree := (.conflictDup 2 4 7 10)
theorem t178513_ok : checkTreeNode 11 72 12 [2,8,11,1,0,6,0,3,4,5] [] [] t178513 = true := by
  decide +kernel
def t178512 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t178512_ok : checkTreeNode 11 72 12 [2,8,0,1,0,6,0,3,4,5] [11] [] t178512 = true := by
  decide +kernel
def t178511 : CertTree := (.advance 7 9 t204121)
theorem t178511_ok : checkTreeNode 11 72 12 [2,6,0,1,10,0,4,3,9,5] [] [] t178511 = true := by
  dsimp only [t178511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204121_ok]
  decide +kernel
def t144669 : CertTree := (.advance 7 9 t178521)
theorem t144669_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,10,3,8,4] [] [] t144669 = true := by
  dsimp only [t144669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178521_ok]
  decide +kernel
def t144668 : CertTree := (.conflictDup 4 6 7 10)
theorem t144668_ok : checkTreeNode 11 72 11 [2,7,0,1,5,10,0,3,8,4] [] [] t144668 = true := by
  decide +kernel
def t144667 : CertTree := (.conflictDup 2 4 7 9)
theorem t144667_ok : checkTreeNode 11 72 11 [2,7,10,1,5,0,0,3,8,4] [] [] t144667 = true := by
  decide +kernel
def t144666 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144666_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,0,3,8,4] [10] [] t144666 = true := by
  decide +kernel
def t144665 : CertTree := (.conflictDup 3 6 8 10)
theorem t144665_ok : checkTreeNode 11 72 11 [2,7,0,1,5,8,0,3,10,4] [] [] t144665 = true := by
  decide +kernel
def t144664 : CertTree := (.conflictDup 4 6 6 8)
theorem t144664_ok : checkTreeNode 11 72 11 [2,7,0,1,5,8,10,3,0,4] [] [] t144664 = true := by
  decide +kernel
def t144663 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t144663_ok : checkTreeNode 11 72 11 [2,7,10,1,5,8,0,3,0,4] [] [] t144663 = true := by
  decide +kernel
def t144662 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144662_ok : checkTreeNode 11 72 11 [2,7,0,1,5,8,0,3,0,4] [10] [] t144662 = true := by
  decide +kernel
def t144661 : CertTree := (.branch false t178517 [(2,t178518),(4,t178519),(6,t178520)])
theorem t144661_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,0,3,6,4] [] [] t144661 = true := by
  dsimp only [t144661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178517_ok,t178518_ok,t178519_ok,t178520_ok]
  decide +kernel
def t144660 : CertTree := (.advance 7 9 t178516)
theorem t144660_ok : checkTreeNode 11 72 11 [2,5,0,1,0,10,6,3,8,4] [] [] t144660 = true := by
  dsimp only [t144660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178516_ok]
  decide +kernel
def t144659 : CertTree := (.conflictDup 3 5 7 9)
theorem t144659_ok : checkTreeNode 11 72 11 [2,5,0,1,10,0,6,3,8,4] [] [] t144659 = true := by
  decide +kernel
def t144658 : CertTree := (.conflictDup 1 3 7 10)
theorem t144658_ok : checkTreeNode 11 72 11 [2,5,10,1,0,0,6,3,8,4] [] [] t144658 = true := by
  decide +kernel
def t144657 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144657_ok : checkTreeNode 11 72 11 [2,5,0,1,0,0,6,3,8,4] [10] [] t144657 = true := by
  decide +kernel
def t144656 : CertTree := (.conflictDup 5 7 8 10)
theorem t144656_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,6,3,10,4] [] [] t144656 = true := by
  decide +kernel
def t144655 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t144655_ok : checkTreeNode 11 72 11 [2,5,0,1,10,8,6,3,0,4] [] [] t144655 = true := by
  decide +kernel
def t144654 : CertTree := (.conflictDup 0 3 5 8)
theorem t144654_ok : checkTreeNode 11 72 11 [2,5,10,1,0,8,6,3,0,4] [] [] t144654 = true := by
  decide +kernel
def t144653 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t144653_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,6,3,0,4] [10] [] t144653 = true := by
  decide +kernel
def t144652 : CertTree := (.conflictDup 4 6 7 10)
theorem t144652_ok : checkTreeNode 11 72 11 [2,5,0,1,10,6,8,3,9,4] [] [] t144652 = true := by
  decide +kernel
def t144651 : CertTree := (.conflictDup 1 4 7 10)
theorem t144651_ok : checkTreeNode 11 72 11 [2,5,10,1,0,6,8,3,9,4] [] [] t144651 = true := by
  decide +kernel
def t144650 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144650_ok : checkTreeNode 11 72 11 [2,5,0,1,0,6,8,3,9,4] [10] [] t144650 = true := by
  decide +kernel
def t144649 : CertTree := (.conflictDup 4 6 8 10)
theorem t144649_ok : checkTreeNode 11 72 11 [2,5,0,1,8,6,0,3,10,4] [] [] t144649 = true := by
  decide +kernel
def t144648 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t144648_ok : checkTreeNode 11 72 11 [2,5,0,1,8,6,10,3,0,4] [] [] t144648 = true := by
  decide +kernel
def t144647 : CertTree := (.conflictDup 1 3 3 6)
theorem t144647_ok : checkTreeNode 11 72 11 [2,5,10,1,8,6,0,3,0,4] [] [] t144647 = true := by
  decide +kernel
def t144646 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144646_ok : checkTreeNode 11 72 11 [2,5,0,1,8,6,0,3,0,4] [10] [] t144646 = true := by
  decide +kernel
def t144645 : CertTree := (.branch false t178512 [(2,t178513),(4,t178514),(6,t178515)])
theorem t144645_ok : checkTreeNode 11 72 11 [2,8,0,1,0,6,0,3,4,5] [] [] t144645 = true := by
  dsimp only [t144645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178512_ok,t178513_ok,t178514_ok,t178515_ok]
  decide +kernel
def t144644 : CertTree := (.conflictDup 5 7 8 10)
theorem t144644_ok : checkTreeNode 11 72 11 [2,6,0,1,0,10,4,3,9,5] [] [] t144644 = true := by
  decide +kernel
def t144643 : CertTree := (.advance 3 5 t178511)
theorem t144643_ok : checkTreeNode 11 72 11 [2,6,0,1,10,0,4,3,9,5] [] [] t144643 = true := by
  dsimp only [t144643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178511_ok]
  decide +kernel
def t144642 : CertTree := (.conflictDup 1 4 7 10)
theorem t144642_ok : checkTreeNode 11 72 11 [2,6,10,1,0,0,4,3,9,5] [] [] t144642 = true := by
  decide +kernel
def t144641 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144641_ok : checkTreeNode 11 72 11 [2,6,0,1,0,0,4,3,9,5] [10] [] t144641 = true := by
  decide +kernel
def t105446 : CertTree := (.conflictDup 5 7 7 10)
theorem t105446_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,9,3,7,4] [] [] t105446 = true := by
  decide +kernel
def t105445 : CertTree := (.conflictDup 4 6 7 10)
theorem t105445_ok : checkTreeNode 11 72 10 [2,6,0,1,9,5,0,3,7,4] [] [] t105445 = true := by
  decide +kernel
def t105444 : CertTree := (.conflictDup 2 4 7 9)
theorem t105444_ok : checkTreeNode 11 72 10 [2,6,9,1,0,5,0,3,7,4] [] [] t105444 = true := by
  decide +kernel
def t105443 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105443_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,0,3,7,4] [9] [] t105443 = true := by
  decide +kernel
def t105442 : CertTree := (.conflictDup 3 6 7 10)
theorem t105442_ok : checkTreeNode 11 72 10 [2,0,0,1,5,9,7,3,8,4] [] [] t105442 = true := by
  decide +kernel
def t105441 : CertTree := (.conflictDup 2 5 7 10)
theorem t105441_ok : checkTreeNode 11 72 10 [2,0,9,1,5,0,7,3,8,4] [] [] t105441 = true := by
  decide +kernel
def t105440 : CertTree := (.conflictDup 0 2 7 9)
theorem t105440_ok : checkTreeNode 11 72 10 [2,9,0,1,5,0,7,3,8,4] [] [] t105440 = true := by
  decide +kernel
def t105439 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105439_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,7,3,8,4] [9] [] t105439 = true := by
  decide +kernel
def t105438 : CertTree := (.conflictDup 3 6 8 10)
theorem t105438_ok : checkTreeNode 11 72 10 [2,8,0,1,5,7,0,3,9,4] [] [] t105438 = true := by
  decide +kernel
def t105437 : CertTree := (.conflictDup 4 6 6 8)
theorem t105437_ok : checkTreeNode 11 72 10 [2,8,0,1,5,7,9,3,0,4] [] [] t105437 = true := by
  decide +kernel
def t105436 : CertTree := (.conflictDup 0 2 2 4)
theorem t105436_ok : checkTreeNode 11 72 10 [2,8,9,1,5,7,0,3,0,4] [] [] t105436 = true := by
  decide +kernel
def t105435 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t105435_ok : checkTreeNode 11 72 10 [2,8,0,1,5,7,0,3,0,4] [9] [] t105435 = true := by
  decide +kernel
def t105434 : CertTree := (.branch false t144666 [(2,t144667),(5,t144668),(6,t144669)])
theorem t105434_ok : checkTreeNode 11 72 10 [2,7,0,1,5,0,0,3,8,4] [] [] t105434 = true := by
  dsimp only [t105434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144666_ok,t144667_ok,t144668_ok,t144669_ok]
  decide +kernel
def t105433 : CertTree := (.branch false t144662 [(2,t144663),(6,t144664),(8,t144665)])
theorem t105433_ok : checkTreeNode 11 72 10 [2,7,0,1,5,8,0,3,0,4] [] [] t105433 = true := by
  dsimp only [t105433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144662_ok,t144663_ok,t144664_ok,t144665_ok]
  decide +kernel
def t105432 : CertTree := (.advance 8 10 t144661)
theorem t105432_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,0,3,6,4] [] [] t105432 = true := by
  dsimp only [t105432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144661_ok]
  decide +kernel
def t105431 : CertTree := (.branch false t144657 [(2,t144658),(4,t144659),(5,t144660)])
theorem t105431_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,6,3,8,4] [] [] t105431 = true := by
  dsimp only [t105431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144657_ok,t144658_ok,t144659_ok,t144660_ok]
  decide +kernel
def t105430 : CertTree := (.branch false t144653 [(2,t144654),(4,t144655),(8,t144656)])
theorem t105430_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,6,3,0,4] [] [] t105430 = true := by
  dsimp only [t105430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144653_ok,t144654_ok,t144655_ok,t144656_ok]
  decide +kernel
def t105429 : CertTree := (.conflictDup 6 8 8 10)
theorem t105429_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,9,3,8,4] [] [] t105429 = true := by
  decide +kernel
def t105428 : CertTree := (.conflictDup 4 6 7 10)
theorem t105428_ok : checkTreeNode 11 72 10 [2,5,0,1,9,6,0,3,8,4] [] [] t105428 = true := by
  decide +kernel
def t105427 : CertTree := (.conflictDup 1 4 7 10)
theorem t105427_ok : checkTreeNode 11 72 10 [2,5,9,1,0,6,0,3,8,4] [] [] t105427 = true := by
  decide +kernel
def t105426 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t105426_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,0,3,8,4] [9] [] t105426 = true := by
  decide +kernel
def t105425 : CertTree := (.branch false t144650 [(2,t144651),(4,t144652)])
theorem t105425_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,8,3,9,4] [] [] t105425 = true := by
  dsimp only [t105425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144650_ok,t144651_ok,t144652_ok]
  decide +kernel
def t105424 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t105424_ok : checkTreeNode 11 72 10 [2,5,0,1,9,6,8,3,0,4] [] [] t105424 = true := by
  decide +kernel
def t105423 : CertTree := (.conflictDup 0 4 5 8)
theorem t105423_ok : checkTreeNode 11 72 10 [2,5,9,1,0,6,8,3,0,4] [] [] t105423 = true := by
  decide +kernel
def t105422 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105422_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,8,3,0,4] [9] [] t105422 = true := by
  decide +kernel
def t105421 : CertTree := (.branch false t144646 [(2,t144647),(6,t144648),(8,t144649)])
theorem t105421_ok : checkTreeNode 11 72 10 [2,5,0,1,8,6,0,3,0,4] [] [] t105421 = true := by
  dsimp only [t105421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144646_ok,t144647_ok,t144648_ok,t144649_ok]
  decide +kernel
def t105420 : CertTree := (.advance 0 2 t144645)
theorem t105420_ok : checkTreeNode 11 72 10 [2,8,0,1,0,6,0,3,4,5] [] [] t105420 = true := by
  dsimp only [t105420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144645_ok]
  decide +kernel
def t105419 : CertTree := (.branch false t144641 [(2,t144642),(4,t144643),(5,t144644)])
theorem t105419_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,4,3,9,5] [] [] t105419 = true := by
  dsimp only [t105419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144641_ok,t144642_ok,t144643_ok,t144644_ok]
  decide +kernel
def t105418 : CertTree := (.dual 10000 [(833,p 0x54a4a0524e29262241482c518820c2),(556,p 0x2a525029271a294824418820c2)] [])
theorem t105418_ok : checkTreeNode 11 72 10 [2,6,0,1,0,9,4,3,0,5] [] [] t105418 = true := by
  decide +kernel
def t105417 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t105417_ok : checkTreeNode 11 72 10 [2,6,0,1,9,0,4,3,0,5] [] [] t105417 = true := by
  decide +kernel
def t105416 : CertTree := (.dual 10002 [(833,p 0x2a525029272288c520528c2944),(834,p 0xa94940a49c89e2948)] [])
theorem t105416_ok : checkTreeNode 11 72 10 [2,6,9,1,0,0,4,3,0,5] [] [] t105416 = true := by
  decide +kernel
def t105415 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t105415_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,4,3,0,5] [9] [] t105415 = true := by
  decide +kernel
def t66406 : CertTree := (.branch false t105443 [(2,t105444),(4,t105445),(6,t105446)])
theorem t66406_ok : checkTreeNode 11 72 9 [2,6,0,1,0,5,0,3,7,4] [] [] t66406 = true := by
  dsimp only [t66406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105443_ok,t105444_ok,t105445_ok,t105446_ok]
  decide +kernel
def t66405 : CertTree := (.conflictDup 6 8 8 10)
theorem t66405_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,8,3,7,4] [] [] t66405 = true := by
  decide +kernel
def t66404 : CertTree := (.conflictDup 3 6 7 10)
theorem t66404_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,0,3,7,4] [] [] t66404 = true := by
  decide +kernel
def t66403 : CertTree := (.conflictDup 2 5 7 10)
theorem t66403_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,0,3,7,4] [] [] t66403 = true := by
  decide +kernel
def t66402 : CertTree := (.conflictDup 0 2 7 9)
theorem t66402_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,0,3,7,4] [] [] t66402 = true := by
  decide +kernel
def t66401 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t66401_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,0,3,7,4] [8] [] t66401 = true := by
  decide +kernel
def t66400 : CertTree := (.branch false t105439 [(1,t105440),(2,t105441),(5,t105442)])
theorem t66400_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,7,3,8,4] [] [] t66400 = true := by
  dsimp only [t66400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105439_ok,t105440_ok,t105441_ok,t105442_ok]
  decide +kernel
def t66399 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66399_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,7,3,0,4] [] [] t66399 = true := by
  decide +kernel
def t66398 : CertTree := (.dual 10000 [(263,p 0x54a4a0524e548314398818c3162882),(1053,p 0x2a5250292722398a18c4122082),(789,p 0x525218c60a1082)] [])
theorem t66398_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,7,3,0,4] [] [] t66398 = true := by
  decide +kernel
def t66397 : CertTree := (.conflictDup 0 2 6 8)
theorem t66397_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,7,3,0,4] [] [] t66397 = true := by
  decide +kernel
def t66396 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t66396_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,7,3,0,4] [8] [] t66396 = true := by
  decide +kernel
def t66395 : CertTree := (.conflictDup 4 6 8 10)
theorem t66395_ok : checkTreeNode 11 72 9 [2,0,0,1,5,7,0,3,8,4] [] [] t66395 = true := by
  decide +kernel
def t66394 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66394_ok : checkTreeNode 11 72 9 [2,0,0,1,5,7,8,3,0,4] [] [] t66394 = true := by
  decide +kernel
def t66393 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t66393_ok : checkTreeNode 11 72 9 [2,0,8,1,5,7,0,3,0,4] [] [] t66393 = true := by
  decide +kernel
def t66392 : CertTree := (.branch false t105435 [(2,t105436),(6,t105437),(8,t105438)])
theorem t66392_ok : checkTreeNode 11 72 9 [2,8,0,1,5,7,0,3,0,4] [] [] t66392 = true := by
  dsimp only [t66392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105435_ok,t105436_ok,t105437_ok,t105438_ok]
  decide +kernel
def t66391 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t66391_ok : checkTreeNode 11 72 9 [2,0,0,1,5,7,0,3,0,4] [8] [] t66391 = true := by
  decide +kernel
def t66390 : CertTree := (.advance 0 2 t105434)
theorem t66390_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,0,3,8,4] [] [] t66390 = true := by
  dsimp only [t66390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105434_ok]
  decide +kernel
def t66389 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t66389_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,8,3,0,4] [] [] t66389 = true := by
  decide +kernel
def t66388 : CertTree := (.advance 0 2 t105433)
theorem t66388_ok : checkTreeNode 11 72 9 [2,7,0,1,5,8,0,3,0,4] [] [] t66388 = true := by
  dsimp only [t66388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105433_ok]
  decide +kernel
def t66387 : CertTree := (.conflictDup 0 2 2 4)
theorem t66387_ok : checkTreeNode 11 72 9 [2,7,8,1,5,0,0,3,0,4] [] [] t66387 = true := by
  decide +kernel
def t66386 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t66386_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,0,3,0,4] [8] [] t66386 = true := by
  decide +kernel
def t66385 : CertTree := (.dual 2 [(1,p 0xd2c529020c6),(1,p 0x318c)] [])
theorem t66385_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,8,3,6,4] [] [] t66385 = true := by
  decide +kernel
def t66384 : CertTree := (.advance 7 9 t105432)
theorem t66384_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,0,3,6,4] [] [] t66384 = true := by
  dsimp only [t66384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105432_ok]
  decide +kernel
def t66383 : CertTree := (.conflictDup 3 5 7 9)
theorem t66383_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,0,3,6,4] [] [] t66383 = true := by
  decide +kernel
def t66382 : CertTree := (.conflictDup 1 3 7 10)
theorem t66382_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,0,3,6,4] [] [] t66382 = true := by
  decide +kernel
def t66381 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66381_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,0,3,6,4] [8] [] t66381 = true := by
  decide +kernel
def t66380 : CertTree := (.advance 6 8 t105431)
theorem t66380_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,6,3,8,4] [] [] t66380 = true := by
  dsimp only [t66380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105431_ok]
  decide +kernel
def t66379 : CertTree := (.advance 6 8 t105430)
theorem t66379_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,6,3,0,4] [] [] t66379 = true := by
  dsimp only [t66379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105430_ok]
  decide +kernel
def t66378 : CertTree := (.conflictDup 3 5 6 8)
theorem t66378_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,6,3,0,4] [] [] t66378 = true := by
  decide +kernel
def t66377 : CertTree := (.conflictDup 2 4 6 8)
theorem t66377_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,6,3,0,4] [] [] t66377 = true := by
  decide +kernel
def t66376 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66376_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,6,3,0,4] [8] [] t66376 = true := by
  decide +kernel
def t66375 : CertTree := (.branch false t105426 [(2,t105427),(4,t105428),(6,t105429)])
theorem t66375_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,0,3,8,4] [] [] t66375 = true := by
  dsimp only [t66375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105426_ok,t105427_ok,t105428_ok,t105429_ok]
  decide +kernel
def t66374 : CertTree := (.branch false t105422 [(2,t105423),(4,t105424),(8,t105425)])
theorem t66374_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,8,3,0,4] [] [] t66374 = true := by
  dsimp only [t66374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105422_ok,t105423_ok,t105424_ok,t105425_ok]
  decide +kernel
def t66373 : CertTree := (.advance 3 5 t105421)
theorem t66373_ok : checkTreeNode 11 72 9 [2,5,0,1,8,6,0,3,0,4] [] [] t66373 = true := by
  dsimp only [t66373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105421_ok]
  decide +kernel
def t66372 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66372_ok : checkTreeNode 11 72 9 [2,5,8,1,0,6,0,3,0,4] [] [] t66372 = true := by
  decide +kernel
def t66371 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66371_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,0,3,0,4] [8] [] t66371 = true := by
  decide +kernel
def t66370 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t66370_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,8,3,4,5] [] [] t66370 = true := by
  decide +kernel
def t66369 : CertTree := (.conflictDup 3 5 8 10)
theorem t66369_ok : checkTreeNode 11 72 9 [2,0,0,1,8,6,0,3,4,5] [] [] t66369 = true := by
  decide +kernel
def t66368 : CertTree := (.conflictDup 2 4 8 10)
theorem t66368_ok : checkTreeNode 11 72 9 [2,0,8,1,0,6,0,3,4,5] [] [] t66368 = true := by
  decide +kernel
def t66367 : CertTree := (.advance 8 10 t105420)
theorem t66367_ok : checkTreeNode 11 72 9 [2,8,0,1,0,6,0,3,4,5] [] [] t66367 = true := by
  dsimp only [t66367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105420_ok]
  decide +kernel
def t66366 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66366_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,0,3,4,5] [8] [] t66366 = true := by
  decide +kernel
def t66365 : CertTree := (.conflictDup 5 7 7 10)
theorem t66365_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,8,3,4,6] [] [] t66365 = true := by
  decide +kernel
def t66364 : CertTree := (.conflictDup 4 6 7 10)
theorem t66364_ok : checkTreeNode 11 72 9 [2,0,0,1,8,5,0,3,4,6] [] [] t66364 = true := by
  decide +kernel
def t66363 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t66363_ok : checkTreeNode 11 72 9 [2,0,8,1,0,5,0,3,4,6] [] [] t66363 = true := by
  decide +kernel
def t66362 : CertTree := (.conflictDup 0 2 8 10)
theorem t66362_ok : checkTreeNode 11 72 9 [2,8,0,1,0,5,0,3,4,6] [] [] t66362 = true := by
  decide +kernel
def t66361 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66361_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,0,3,4,6] [8] [] t66361 = true := by
  decide +kernel
def t66360 : CertTree := (.branch false t105415 [(2,t105416),(4,t105417),(5,t105418),(8,t105419)])
theorem t66360_ok : checkTreeNode 11 72 9 [2,6,0,1,0,0,4,3,0,5] [] [] t66360 = true := by
  dsimp only [t66360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105415_ok,t105416_ok,t105417_ok,t105418_ok,t105419_ok]
  decide +kernel
def t35169 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t35169_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,7,3,5,4] [] [] t35169 = true := by
  decide +kernel
def t35168 : CertTree := (.conflictDup 3 5 7 9)
theorem t35168_ok : checkTreeNode 11 72 8 [2,0,0,1,7,6,0,3,5,4] [] [] t35168 = true := by
  decide +kernel
def t35167 : CertTree := (.conflictDup 2 4 7 9)
theorem t35167_ok : checkTreeNode 11 72 8 [2,0,7,1,0,6,0,3,5,4] [] [] t35167 = true := by
  decide +kernel
def t35166 : CertTree := (.conflictDup 0 2 8 10)
theorem t35166_ok : checkTreeNode 11 72 8 [2,7,0,1,0,6,0,3,5,4] [] [] t35166 = true := by
  decide +kernel
def t35165 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35165_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,0,3,5,4] [7] [] t35165 = true := by
  decide +kernel
def t35164 : CertTree := (.conflictDup 6 8 8 10)
theorem t35164_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,7,3,6,4] [] [] t35164 = true := by
  decide +kernel
def t35163 : CertTree := (.conflictDup 3 6 7 10)
theorem t35163_ok : checkTreeNode 11 72 8 [2,0,0,1,7,5,0,3,6,4] [] [] t35163 = true := by
  decide +kernel
def t35162 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35162_ok : checkTreeNode 11 72 8 [2,0,7,1,0,5,0,3,6,4] [] [] t35162 = true := by
  decide +kernel
def t35161 : CertTree := (.conflictDup 0 2 7 9)
theorem t35161_ok : checkTreeNode 11 72 8 [2,7,0,1,0,5,0,3,6,4] [] [] t35161 = true := by
  decide +kernel
def t35160 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35160_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,0,3,6,4] [7] [] t35160 = true := by
  decide +kernel
def t35159 : CertTree := (.advance 0 2 t66406)
theorem t35159_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,0,3,7,4] [] [] t35159 = true := by
  dsimp only [t35159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66406_ok]
  decide +kernel
def t35158 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35158_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,7,3,0,4] [] [] t35158 = true := by
  decide +kernel
def t35157 : CertTree := (.conflictDup 0 2 3 5)
theorem t35157_ok : checkTreeNode 11 72 8 [2,6,0,1,7,5,0,3,0,4] [] [] t35157 = true := by
  decide +kernel
def t35156 : CertTree := (.conflictDup 0 2 2 4)
theorem t35156_ok : checkTreeNode 11 72 8 [2,6,7,1,0,5,0,3,0,4] [] [] t35156 = true := by
  decide +kernel
def t35155 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35155_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,0,3,0,4] [7] [] t35155 = true := by
  decide +kernel
def t35154 : CertTree := (.branch false t66401 [(1,t66402),(2,t66403),(5,t66404),(6,t66405)])
theorem t35154_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,0,3,7,4] [] [] t35154 = true := by
  dsimp only [t35154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66401_ok,t66402_ok,t66403_ok,t66404_ok,t66405_ok]
  decide +kernel
def t35153 : CertTree := (.branch false t66396 [(1,t66397),(2,t66398),(5,t66399),(8,t66400)])
theorem t35153_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,7,3,0,4] [] [] t35153 = true := by
  dsimp only [t35153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66396_ok,t66397_ok,t66398_ok,t66399_ok,t66400_ok]
  decide +kernel
def t35152 : CertTree := (.branch false t66391 [(1,t66392),(2,t66393),(6,t66394),(8,t66395)])
theorem t35152_ok : checkTreeNode 11 72 8 [2,0,0,1,5,7,0,3,0,4] [] [] t35152 = true := by
  dsimp only [t35152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66391_ok,t66392_ok,t66393_ok,t66394_ok,t66395_ok]
  decide +kernel
def t35151 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t35151_ok : checkTreeNode 11 72 8 [2,0,7,1,5,0,0,3,0,4] [] [] t35151 = true := by
  decide +kernel
def t35150 : CertTree := (.branch false t66386 [(2,t66387),(5,t66388),(6,t66389),(8,t66390)])
theorem t35150_ok : checkTreeNode 11 72 8 [2,7,0,1,5,0,0,3,0,4] [] [] t35150 = true := by
  dsimp only [t35150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66386_ok,t66387_ok,t66388_ok,t66389_ok,t66390_ok]
  decide +kernel
def t35149 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t35149_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,0,3,0,4] [7] [] t35149 = true := by
  decide +kernel
def t35148 : CertTree := (.branch false t66381 [(2,t66382),(4,t66383),(5,t66384),(6,t66385)])
theorem t35148_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,0,3,6,4] [] [] t35148 = true := by
  dsimp only [t35148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66381_ok,t66382_ok,t66383_ok,t66384_ok,t66385_ok]
  decide +kernel
def t35147 : CertTree := (.branch false t66376 [(2,t66377),(4,t66378),(5,t66379),(8,t66380)])
theorem t35147_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,6,3,0,4] [] [] t35147 = true := by
  dsimp only [t35147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66376_ok,t66377_ok,t66378_ok,t66379_ok,t66380_ok]
  decide +kernel
def t35146 : CertTree := (.branch false t66371 [(2,t66372),(4,t66373),(6,t66374),(8,t66375)])
theorem t35146_ok : checkTreeNode 11 72 8 [2,5,0,1,0,6,0,3,0,4] [] [] t35146 = true := by
  dsimp only [t35146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66371_ok,t66372_ok,t66373_ok,t66374_ok,t66375_ok]
  decide +kernel
def t35145 : CertTree := (.branch false t66366 [(1,t66367),(2,t66368),(4,t66369),(6,t66370)])
theorem t35145_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,0,3,4,5] [] [] t35145 = true := by
  dsimp only [t35145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66366_ok,t66367_ok,t66368_ok,t66369_ok,t66370_ok]
  decide +kernel
def t35144 : CertTree := (.branch false t66361 [(1,t66362),(2,t66363),(4,t66364),(6,t66365)])
theorem t35144_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,0,3,4,6] [] [] t35144 = true := by
  dsimp only [t35144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66361_ok,t66362_ok,t66363_ok,t66364_ok,t66365_ok]
  decide +kernel
def t35143 : CertTree := (.advance 0 2 t66360)
theorem t35143_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,4,3,0,5] [] [] t35143 = true := by
  dsimp only [t35143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66360_ok]
  decide +kernel
def t15748 : CertTree := (.conflictDup 6 8 8 10)
theorem t15748_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,6,3,5,4] [] [] t15748 = true := by
  decide +kernel
def t15747 : CertTree := (.branch false t35165 [(1,t35166),(2,t35167),(4,t35168),(6,t35169)])
theorem t15747_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,0,3,5,4] [] [] t15747 = true := by
  dsimp only [t15747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35165_ok,t35166_ok,t35167_ok,t35168_ok,t35169_ok]
  decide +kernel
def t15746 : CertTree := (.dual 16 [(3,p 0x2668c628631058a1082),(1,p 0x2268c628631058a1082),(1,p 0x44631848a1082),(1,p 0x3c631848a1082),(2,p 0xf18c60a1082)] [])
theorem t15746_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,0,3,5,4] [] [] t15746 = true := by
  decide +kernel
def t15745 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t15745_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,0,3,5,4] [] [] t15745 = true := by
  decide +kernel
def t15744 : CertTree := (.conflictDup 0 2 7 9)
theorem t15744_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,0,3,5,4] [] [] t15744 = true := by
  decide +kernel
def t15743 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15743_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,0,3,5,4] [6] [] t15743 = true := by
  decide +kernel
def t15742 : CertTree := (.dual 10003 [(323,p 0x154482905922082),(645,p 0x113c62905922082),(1613,p 0xd2c529048a1082),(967,p 0x63181084)] [])
theorem t15742_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,3,6,4] [] [] t15742 = true := by
  decide +kernel
def t15741 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15741_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,5,3,0,4] [] [] t15741 = true := by
  decide +kernel
def t15740 : CertTree := (.dual 9997 [(588,p 0xa94940a49c99062883105962882),(588,p 0xa94940a49c88e62873105962082),(1177,p 0x94a41084),(1176,p 0x4a52)] [])
theorem t15740_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,5,3,0,4] [] [] t15740 = true := by
  decide +kernel
def t15739 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t15739_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,5,3,0,4] [] [] t15739 = true := by
  decide +kernel
def t15738 : CertTree := (.conflictDup 0 2 6 8)
theorem t15738_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,5,3,0,4] [] [] t15738 = true := by
  decide +kernel
def t15737 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t15737_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,3,0,4] [6] [] t15737 = true := by
  decide +kernel
def t15736 : CertTree := (.branch false t35160 [(1,t35161),(2,t35162),(4,t35163),(6,t35164)])
theorem t15736_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,3,6,4] [] [] t15736 = true := by
  dsimp only [t15736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35160_ok,t35161_ok,t35162_ok,t35163_ok,t35164_ok]
  decide +kernel
def t15735 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15735_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,6,3,0,4] [] [] t15735 = true := by
  decide +kernel
def t15734 : CertTree := (.dual 3333 [(117,p 0xa94941528e612728939069a3082),(146,p 0xa94941524e610728839069a3082),(88,p 0xa94940739c48a1082),(263,p 0x1525280a1082)] [])
theorem t15734_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,0,3,0,4] [] [] t15734 = true := by
  decide +kernel
def t15733 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15733_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,0,3,0,4] [] [] t15733 = true := by
  decide +kernel
def t15732 : CertTree := (.branch false t35155 [(2,t35156),(4,t35157),(6,t35158),(8,t35159)])
theorem t15732_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,0,3,0,4] [] [] t15732 = true := by
  dsimp only [t15732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35155_ok,t35156_ok,t35157_ok,t35158_ok,t35159_ok]
  decide +kernel
def t15731 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t15731_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,3,0,4] [6] [] t15731 = true := by
  decide +kernel
def t15730 : CertTree := (.branch false t35149 [(1,t35150),(2,t35151),(5,t35152),(6,t35153),(8,t35154)])
theorem t15730_ok : checkTreeNode 11 72 7 [2,0,0,1,5,0,0,3,0,4] [] [] t15730 = true := by
  dsimp only [t15730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35149_ok,t35150_ok,t35151_ok,t35152_ok,t35153_ok,t35154_ok]
  decide +kernel
def t15729 : CertTree := (.advance 0 2 t35148)
theorem t15729_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,0,3,6,4] [] [] t15729 = true := by
  dsimp only [t15729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35148_ok]
  decide +kernel
def t15728 : CertTree := (.advance 0 2 t35147)
theorem t15728_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,6,3,0,4] [] [] t15728 = true := by
  dsimp only [t15728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35147_ok]
  decide +kernel
def t15727 : CertTree := (.advance 0 2 t35146)
theorem t15727_ok : checkTreeNode 11 72 7 [2,5,0,1,0,6,0,3,0,4] [] [] t15727 = true := by
  dsimp only [t15727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35146_ok]
  decide +kernel
def t15726 : CertTree := (.conflictDup 0 2 3 5)
theorem t15726_ok : checkTreeNode 11 72 7 [2,5,0,1,6,0,0,3,0,4] [] [] t15726 = true := by
  decide +kernel
def t15725 : CertTree := (.conflictDup 0 2 2 4)
theorem t15725_ok : checkTreeNode 11 72 7 [2,5,6,1,0,0,0,3,0,4] [] [] t15725 = true := by
  decide +kernel
def t15724 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t15724_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,0,3,0,4] [6] [] t15724 = true := by
  decide +kernel
def t15723 : CertTree := (.conflictDup 6 8 8 10)
theorem t15723_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,6,3,4,5] [] [] t15723 = true := by
  decide +kernel
def t15722 : CertTree := (.advance 7 9 t35145)
theorem t15722_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,0,3,4,5] [] [] t15722 = true := by
  dsimp only [t15722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35145_ok]
  decide +kernel
def t15721 : CertTree := (.conflictDup 3 5 7 9)
theorem t15721_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,0,3,4,5] [] [] t15721 = true := by
  decide +kernel
def t15720 : CertTree := (.conflictDup 2 4 7 9)
theorem t15720_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,0,3,4,5] [] [] t15720 = true := by
  decide +kernel
def t15719 : CertTree := (.dual 2 [(1,p 0x44d2c529020c6),(1,p 0x318c)] [])
theorem t15719_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,0,3,4,5] [] [] t15719 = true := by
  decide +kernel
def t15718 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15718_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,0,3,4,5] [6] [] t15718 = true := by
  decide +kernel
def t15717 : CertTree := (.advance 7 9 t35144)
theorem t15717_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,3,4,6] [] [] t15717 = true := by
  dsimp only [t15717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35144_ok]
  decide +kernel
def t15716 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15716_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,6,3,4,0] [] [] t15716 = true := by
  decide +kernel
def t15715 : CertTree := (.conflictDup 3 5 7 9)
theorem t15715_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,0,3,4,0] [] [] t15715 = true := by
  decide +kernel
def t15714 : CertTree := (.conflictDup 2 4 7 9)
theorem t15714_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,0,3,4,0] [] [] t15714 = true := by
  decide +kernel
def t15713 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t15713_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,0,3,4,0] [] [] t15713 = true := by
  decide +kernel
def t15712 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t15712_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,3,4,0] [6] [] t15712 = true := by
  decide +kernel
def t15711 : CertTree := (.dual 10004 [(78,p 0x154c929069a2882),(310,p 0x133c62905922082),(620,p 0x133462905922082),(310,p 0x113462905922082),(232,p 0xd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t15711_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,3,6,5] [] [] t15711 = true := by
  decide +kernel
def t15710 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15710_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,4,3,0,5] [] [] t15710 = true := by
  decide +kernel
def t15709 : CertTree := (.conflictDup 3 5 6 8)
theorem t15709_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,4,3,0,5] [] [] t15709 = true := by
  decide +kernel
def t15708 : CertTree := (.conflictDup 2 4 6 8)
theorem t15708_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,4,3,0,5] [] [] t15708 = true := by
  decide +kernel
def t15707 : CertTree := (.advance 6 8 t35143)
theorem t15707_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,4,3,0,5] [] [] t15707 = true := by
  dsimp only [t15707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35143_ok]
  decide +kernel
def t15706 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t15706_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,3,0,5] [6] [] t15706 = true := by
  decide +kernel
def t5410 : CertTree := (.branch false t15743 [(1,t15744),(2,t15745),(4,t15746),(5,t15747),(6,t15748)])
theorem t5410_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,3,5,4] [] [] t5410 = true := by
  dsimp only [t5410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15743_ok,t15744_ok,t15745_ok,t15746_ok,t15747_ok,t15748_ok]
  decide +kernel
def t5409 : CertTree := (.branch false t15737 [(1,t15738),(2,t15739),(4,t15740),(5,t15741),(8,t15742)])
theorem t5409_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,5,3,0,4] [] [] t5409 = true := by
  dsimp only [t5409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15737_ok,t15738_ok,t15739_ok,t15740_ok,t15741_ok,t15742_ok]
  decide +kernel
def t5408 : CertTree := (.branch false t15731 [(1,t15732),(2,t15733),(4,t15734),(6,t15735),(8,t15736)])
theorem t5408_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,0,3,0,4] [] [] t5408 = true := by
  dsimp only [t5408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15731_ok,t15732_ok,t15733_ok,t15734_ok,t15735_ok,t15736_ok]
  decide +kernel
def t5407 : CertTree := (.advance 3 5 t15730)
theorem t5407_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,0,3,0,4] [] [] t5407 = true := by
  dsimp only [t5407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15730_ok]
  decide +kernel
def t5406 : CertTree := (.dual 10002 [(833,p 0x1529282a99a314818a3122082),(834,p 0x1529282689a314814a3122082)] [])
theorem t5406_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,0,3,0,4] [] [] t5406 = true := by
  decide +kernel
def t5405 : CertTree := (.branch false t15724 [(2,t15725),(4,t15726),(5,t15727),(6,t15728),(8,t15729)])
theorem t5405_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,0,3,0,4] [] [] t5405 = true := by
  dsimp only [t5405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15724_ok,t15725_ok,t15726_ok,t15727_ok,t15728_ok,t15729_ok]
  decide +kernel
def t5404 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t5404_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,3,0,4] [5] [] t5404 = true := by
  decide +kernel
def t5403 : CertTree := (.branch false t15718 [(1,t15719),(2,t15720),(4,t15721),(5,t15722),(6,t15723)])
theorem t5403_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,3,4,5] [] [] t5403 = true := by
  dsimp only [t5403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15718_ok,t15719_ok,t15720_ok,t15721_ok,t15722_ok,t15723_ok]
  decide +kernel
def t5402 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t5402_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,5,3,4,0] [] [] t5402 = true := by
  decide +kernel
def t5401 : CertTree := (.branch false t15712 [(1,t15713),(2,t15714),(4,t15715),(6,t15716),(9,t15717)])
theorem t5401_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,0,3,4,0] [] [] t5401 = true := by
  dsimp only [t5401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15712_ok,t15713_ok,t15714_ok,t15715_ok,t15716_ok,t15717_ok]
  decide +kernel
def t5400 : CertTree := (.dual 10000 [(357,p 0x2a529229482a99262883106962882),(357,p 0x2a529229482668c628631058e1882),(2322,p 0x15294914a41134631448a1082),(535,p 0x294a0a1082)] [])
theorem t5400_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,0,3,4,0] [] [] t5400 = true := by
  decide +kernel
def t5399 : CertTree := (.dual 10002 [(556,p 0x2a529229482a99e314818a3122082),(555,p 0x2a529229482a89a314818a3122082),(556,p 0x2a529229482679a314814a3122082),(3889,p 0x5294)] [])
theorem t5399_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,0,3,4,0] [] [] t5399 = true := by
  decide +kernel
def t5398 : CertTree := (.conflictDup 0 2 7 9)
theorem t5398_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,0,3,4,0] [] [] t5398 = true := by
  decide +kernel
def t5397 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t5397_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,3,4,0] [5] [] t5397 = true := by
  decide +kernel
def t5396 : CertTree := (.branch false t15706 [(1,t15707),(2,t15708),(4,t15709),(5,t15710),(8,t15711)])
theorem t5396_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,3,0,5] [] [] t5396 = true := by
  dsimp only [t5396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15706_ok,t15707_ok,t15708_ok,t15709_ok,t15710_ok,t15711_ok]
  decide +kernel
def t5395 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t5395_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,3,5,0] [] [] t5395 = true := by
  decide +kernel
def t5394 : CertTree := (.dual 10001 [(159,p 0x2aa94940a49c524c3c729079e3882),(952,p 0x2aa94940a49c524c3c72906922082),(1111,p 0x1525290a1082),(2857,p 0x5294)] [])
theorem t5394_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,4,3,0,0] [] [] t5394 = true := by
  decide +kernel
def t5393 : CertTree := (.dual 9998 [(816,p 0x2aa94940a49c99062883106962882),(102,p 0x2aa94940a49c88e62873105962882),(102,p 0x1554a4a068c62863105962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5393_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,4,3,0,0] [] [] t5393 = true := by
  decide +kernel
def t5392 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394818a3162882),(2,p 0x2aa94940a49c89e314814a3122082),(2,p 0xaaa52503cd14a40e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t5392_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,4,3,0,0] [] [] t5392 = true := by
  decide +kernel
def t5391 : CertTree := (.conflictDup 0 2 6 8)
theorem t5391_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,4,3,0,0] [] [] t5391 = true := by
  decide +kernel
def t5390 : CertTree := (.dual 30 [(1,p 0x55529281493954472906962882),(2,p 0x55529281493913c62905922082),(2,p 0x2aa94940f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t5390_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,3,0,0] [5] [] t5390 = true := by
  decide +kernel
def t1442 : CertTree := (.dual 30 [(1,p 0xa94a4955554472906962882),(2,p 0xa94a4955513c62905922082),(2,p 0xa94a4953cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t1442_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,0,0,3,0] [4] [] t1442 = true := by
  decide +kernel
def t1441 : CertTree := (.branch false t5404 [(1,t5405),(2,t5406),(4,t5407),(5,t5408),(6,t5409),(8,t5410)])
theorem t1441_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,0,3,0,4] [] [] t1441 = true := by
  dsimp only [t1441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5404_ok,t5405_ok,t5406_ok,t5407_ok,t5408_ok,t5409_ok,t5410_ok]
  decide +kernel
def t1440 : CertTree := (.branch false t5397 [(1,t5398),(2,t5399),(4,t5400),(5,t5401),(6,t5402),(9,t5403)])
theorem t1440_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,0,3,4,0] [] [] t1440 = true := by
  dsimp only [t1440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5397_ok,t5398_ok,t5399_ok,t5400_ok,t5401_ok,t5402_ok,t5403_ok]
  decide +kernel
def t1439 : CertTree := (.branch false t5390 [(1,t5391),(2,t5392),(4,t5393),(5,t5394),(8,t5395),(9,t5396)])
theorem t1439_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,4,3,0,0] [] [] t1439 = true := by
  dsimp only [t1439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5390_ok,t5391_ok,t5392_ok,t5393_ok,t5394_ok,t5395_ok,t5396_ok]
  decide +kernel
end Pure11L72
