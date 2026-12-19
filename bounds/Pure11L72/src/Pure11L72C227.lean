import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224675 : CertTree := (.conflictDup 1 3 7 9)
theorem t224675_ok : checkTreeNode 11 72 15 [5,1,14,4,12,10,3,8,7,2] [] [] t224675 = true := by
  decide +kernel
def t224674 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224674_ok : checkTreeNode 11 72 15 [5,1,0,4,12,10,3,8,7,2] [14] [] t224674 = true := by
  decide +kernel
def t217384 : CertTree := (.branch false t224674 [(2,t224675)])
theorem t217384_ok : checkTreeNode 11 72 14 [5,1,0,4,12,10,3,8,7,2] [] [] t217384 = true := by
  dsimp only [t217384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224674_ok,t224675_ok]
  decide +kernel
def t217383 : CertTree := (.conflictDup 5 7 7 9)
theorem t217383_ok : checkTreeNode 11 72 14 [5,1,0,4,8,13,3,7,9,2] [] [] t217383 = true := by
  decide +kernel
def t217382 : CertTree := (.conflictDup 1 4 7 10)
theorem t217382_ok : checkTreeNode 11 72 14 [5,1,13,4,8,0,3,7,9,2] [] [] t217382 = true := by
  decide +kernel
def t217381 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217381_ok : checkTreeNode 11 72 14 [5,1,0,4,8,0,3,7,9,2] [13] [] t217381 = true := by
  decide +kernel
def t217380 : CertTree := (.conflictDup 3 7 7 9)
theorem t217380_ok : checkTreeNode 11 72 14 [5,1,0,4,8,7,3,13,9,2] [] [] t217380 = true := by
  decide +kernel
def t217379 : CertTree := (.conflictDup 1 4 4 7)
theorem t217379_ok : checkTreeNode 11 72 14 [5,1,13,4,8,7,3,0,9,2] [] [] t217379 = true := by
  decide +kernel
def t217378 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217378_ok : checkTreeNode 11 72 14 [5,1,0,4,8,7,3,0,9,2] [13] [] t217378 = true := by
  decide +kernel
def t217377 : CertTree := (.conflictDup 4 6 6 9)
theorem t217377_ok : checkTreeNode 11 72 14 [5,1,0,4,7,13,3,9,8,2] [] [] t217377 = true := by
  decide +kernel
def t217376 : CertTree := (.conflictDup 0 3 7 10)
theorem t217376_ok : checkTreeNode 11 72 14 [5,1,13,4,7,0,3,9,8,2] [] [] t217376 = true := by
  decide +kernel
def t217375 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217375_ok : checkTreeNode 11 72 14 [5,1,0,4,7,0,3,9,8,2] [13] [] t217375 = true := by
  decide +kernel
def t217374 : CertTree := (.conflictDup 3 7 7 10)
theorem t217374_ok : checkTreeNode 11 72 14 [5,1,0,4,7,9,3,13,8,2] [] [] t217374 = true := by
  decide +kernel
def t217373 : CertTree := (.conflictDup 0 3 4 7)
theorem t217373_ok : checkTreeNode 11 72 14 [5,1,13,4,7,9,3,0,8,2] [] [] t217373 = true := by
  decide +kernel
def t217372 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t217372_ok : checkTreeNode 11 72 14 [5,1,0,4,7,9,3,0,8,2] [13] [] t217372 = true := by
  decide +kernel
def t202666 : CertTree := (.conflictDup 4 6 7 10)
theorem t202666_ok : checkTreeNode 11 72 13 [8,1,0,4,6,12,3,11,5,2] [] [] t202666 = true := by
  decide +kernel
def t202665 : CertTree := (.conflictDup 2 4 7 9)
theorem t202665_ok : checkTreeNode 11 72 13 [8,1,12,4,6,0,3,11,5,2] [] [] t202665 = true := by
  decide +kernel
def t202664 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202664_ok : checkTreeNode 11 72 13 [8,1,0,4,6,0,3,11,5,2] [12] [] t202664 = true := by
  decide +kernel
def t202663 : CertTree := (.conflictDup 4 6 7 9)
theorem t202663_ok : checkTreeNode 11 72 13 [8,1,0,4,6,11,3,12,5,2] [] [] t202663 = true := by
  decide +kernel
def t202662 : CertTree := (.conflictDup 1 4 4 6)
theorem t202662_ok : checkTreeNode 11 72 13 [8,1,12,4,6,11,3,0,5,2] [] [] t202662 = true := by
  decide +kernel
def t202661 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202661_ok : checkTreeNode 11 72 13 [8,1,0,4,6,11,3,0,5,2] [12] [] t202661 = true := by
  decide +kernel
def t202660 : CertTree := (.conflictDup 4 6 6 8)
theorem t202660_ok : checkTreeNode 11 72 13 [6,1,0,4,10,5,3,12,9,2] [] [] t202660 = true := by
  decide +kernel
def t202659 : CertTree := (.conflictDup 0 3 3 6)
theorem t202659_ok : checkTreeNode 11 72 13 [6,1,12,4,10,5,3,0,9,2] [] [] t202659 = true := by
  decide +kernel
def t202658 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202658_ok : checkTreeNode 11 72 13 [6,1,0,4,10,5,3,0,9,2] [12] [] t202658 = true := by
  decide +kernel
def t202657 : CertTree := (.conflictDup 3 6 7 10)
theorem t202657_ok : checkTreeNode 11 72 13 [6,1,0,4,5,12,3,11,8,2] [] [] t202657 = true := by
  decide +kernel
def t202656 : CertTree := (.conflictDup 2 5 7 10)
theorem t202656_ok : checkTreeNode 11 72 13 [6,1,12,4,5,0,3,11,8,2] [] [] t202656 = true := by
  decide +kernel
def t202655 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202655_ok : checkTreeNode 11 72 13 [6,1,0,4,5,0,3,11,8,2] [12] [] t202655 = true := by
  decide +kernel
def t202654 : CertTree := (.conflictDup 3 6 7 9)
theorem t202654_ok : checkTreeNode 11 72 13 [6,1,0,4,5,11,3,12,8,2] [] [] t202654 = true := by
  decide +kernel
def t202653 : CertTree := (.conflictDup 0 3 4 7)
theorem t202653_ok : checkTreeNode 11 72 13 [6,1,12,4,5,11,3,0,8,2] [] [] t202653 = true := by
  decide +kernel
def t202652 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202652_ok : checkTreeNode 11 72 13 [6,1,0,4,5,11,3,0,8,2] [12] [] t202652 = true := by
  decide +kernel
def t202651 : CertTree := (.advance 5 7 t217384)
theorem t202651_ok : checkTreeNode 11 72 13 [5,1,0,4,12,10,3,8,7,2] [] [] t202651 = true := by
  dsimp only [t202651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217384_ok]
  decide +kernel
def t202650 : CertTree := (.conflictDup 1 4 7 10)
theorem t202650_ok : checkTreeNode 11 72 13 [5,1,12,4,0,10,3,8,7,2] [] [] t202650 = true := by
  decide +kernel
def t202649 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202649_ok : checkTreeNode 11 72 13 [5,1,0,4,0,10,3,8,7,2] [12] [] t202649 = true := by
  decide +kernel
def t202648 : CertTree := (.conflictDup 5 7 7 9)
theorem t202648_ok : checkTreeNode 11 72 13 [5,1,0,4,10,12,3,8,7,2] [] [] t202648 = true := by
  decide +kernel
def t202647 : CertTree := (.conflictDup 1 4 7 10)
theorem t202647_ok : checkTreeNode 11 72 13 [5,1,12,4,10,0,3,8,7,2] [] [] t202647 = true := by
  decide +kernel
def t202646 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202646_ok : checkTreeNode 11 72 13 [5,1,0,4,10,0,3,8,7,2] [12] [] t202646 = true := by
  decide +kernel
def t202645 : CertTree := (.conflictDup 4 6 6 9)
theorem t202645_ok : checkTreeNode 11 72 13 [5,1,0,4,12,8,3,10,7,2] [] [] t202645 = true := by
  decide +kernel
def t202644 : CertTree := (.conflictDup 1 4 7 9)
theorem t202644_ok : checkTreeNode 11 72 13 [5,1,12,4,0,8,3,10,7,2] [] [] t202644 = true := by
  decide +kernel
def t202643 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202643_ok : checkTreeNode 11 72 13 [5,1,0,4,0,8,3,10,7,2] [12] [] t202643 = true := by
  decide +kernel
def t202642 : CertTree := (.conflictDup 4 7 7 10)
theorem t202642_ok : checkTreeNode 11 72 13 [5,1,0,4,10,8,3,12,7,2] [] [] t202642 = true := by
  decide +kernel
def t202641 : CertTree := (.conflictDup 0 3 4 6)
theorem t202641_ok : checkTreeNode 11 72 13 [5,1,12,4,10,8,3,0,7,2] [] [] t202641 = true := by
  decide +kernel
def t202640 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t202640_ok : checkTreeNode 11 72 13 [5,1,0,4,10,8,3,0,7,2] [12] [] t202640 = true := by
  decide +kernel
def t202639 : CertTree := (.branch false t217381 [(2,t217382),(5,t217383)])
theorem t202639_ok : checkTreeNode 11 72 13 [5,1,0,4,8,0,3,7,9,2] [] [] t202639 = true := by
  dsimp only [t202639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217381_ok,t217382_ok,t217383_ok]
  decide +kernel
def t202638 : CertTree := (.branch false t217378 [(2,t217379),(7,t217380)])
theorem t202638_ok : checkTreeNode 11 72 13 [5,1,0,4,8,7,3,0,9,2] [] [] t202638 = true := by
  dsimp only [t202638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217378_ok,t217379_ok,t217380_ok]
  decide +kernel
def t202637 : CertTree := (.branch false t217375 [(2,t217376),(5,t217377)])
theorem t202637_ok : checkTreeNode 11 72 13 [5,1,0,4,7,0,3,9,8,2] [] [] t202637 = true := by
  dsimp only [t202637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217375_ok,t217376_ok,t217377_ok]
  decide +kernel
def t202636 : CertTree := (.branch false t217372 [(2,t217373),(7,t217374)])
theorem t202636_ok : checkTreeNode 11 72 13 [5,1,0,4,7,9,3,0,8,2] [] [] t202636 = true := by
  dsimp only [t202636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217372_ok,t217373_ok,t217374_ok]
  decide +kernel
def t176357 : CertTree := (.branch false t202664 [(2,t202665),(5,t202666)])
theorem t176357_ok : checkTreeNode 11 72 12 [8,1,0,4,6,0,3,11,5,2] [] [] t176357 = true := by
  dsimp only [t176357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202664_ok,t202665_ok,t202666_ok]
  decide +kernel
def t176356 : CertTree := (.branch false t202661 [(2,t202662),(7,t202663)])
theorem t176356_ok : checkTreeNode 11 72 12 [8,1,0,4,6,11,3,0,5,2] [] [] t176356 = true := by
  dsimp only [t176356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202661_ok,t202662_ok,t202663_ok]
  decide +kernel
def t176355 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t176355_ok : checkTreeNode 11 72 12 [8,1,11,4,6,0,3,0,5,2] [] [] t176355 = true := by
  decide +kernel
def t176354 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t176354_ok : checkTreeNode 11 72 12 [8,1,0,4,6,0,3,0,5,2] [11] [] t176354 = true := by
  decide +kernel
def t176353 : CertTree := (.conflictDup 4 6 6 10)
theorem t176353_ok : checkTreeNode 11 72 12 [6,1,0,4,9,11,3,5,10,2] [] [] t176353 = true := by
  decide +kernel
def t176352 : CertTree := (.conflictDup 1 3 8 10)
theorem t176352_ok : checkTreeNode 11 72 12 [6,1,11,4,9,0,3,5,10,2] [] [] t176352 = true := by
  decide +kernel
def t176351 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176351_ok : checkTreeNode 11 72 12 [6,1,0,4,9,0,3,5,10,2] [11] [] t176351 = true := by
  decide +kernel
def t176350 : CertTree := (.branch false t202658 [(2,t202659),(7,t202660)])
theorem t176350_ok : checkTreeNode 11 72 12 [6,1,0,4,10,5,3,0,9,2] [] [] t176350 = true := by
  dsimp only [t176350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202658_ok,t202659_ok,t202660_ok]
  decide +kernel
def t176349 : CertTree := (.branch false t202655 [(2,t202656),(5,t202657)])
theorem t176349_ok : checkTreeNode 11 72 12 [6,1,0,4,5,0,3,11,8,2] [] [] t176349 = true := by
  dsimp only [t176349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202655_ok,t202656_ok,t202657_ok]
  decide +kernel
def t176348 : CertTree := (.branch false t202652 [(2,t202653),(7,t202654)])
theorem t176348_ok : checkTreeNode 11 72 12 [6,1,0,4,5,11,3,0,8,2] [] [] t176348 = true := by
  dsimp only [t176348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202652_ok,t202653_ok,t202654_ok]
  decide +kernel
def t176347 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t176347_ok : checkTreeNode 11 72 12 [6,1,11,4,5,0,3,0,8,2] [] [] t176347 = true := by
  decide +kernel
def t176346 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t176346_ok : checkTreeNode 11 72 12 [6,1,0,4,5,0,3,0,8,2] [11] [] t176346 = true := by
  decide +kernel
def t176345 : CertTree := (.branch false t202649 [(2,t202650),(4,t202651)])
theorem t176345_ok : checkTreeNode 11 72 12 [5,1,0,4,0,10,3,8,7,2] [] [] t176345 = true := by
  dsimp only [t176345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202649_ok,t202650_ok,t202651_ok]
  decide +kernel
def t176344 : CertTree := (.branch false t202646 [(2,t202647),(5,t202648)])
theorem t176344_ok : checkTreeNode 11 72 12 [5,1,0,4,10,0,3,8,7,2] [] [] t176344 = true := by
  dsimp only [t176344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202646_ok,t202647_ok,t202648_ok]
  decide +kernel
def t176343 : CertTree := (.branch false t202643 [(2,t202644),(4,t202645)])
theorem t176343_ok : checkTreeNode 11 72 12 [5,1,0,4,0,8,3,10,7,2] [] [] t176343 = true := by
  dsimp only [t176343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202643_ok,t202644_ok,t202645_ok]
  decide +kernel
def t176342 : CertTree := (.branch false t202640 [(2,t202641),(7,t202642)])
theorem t176342_ok : checkTreeNode 11 72 12 [5,1,0,4,10,8,3,0,7,2] [] [] t176342 = true := by
  dsimp only [t176342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202640_ok,t202641_ok,t202642_ok]
  decide +kernel
def t176341 : CertTree := (.conflictDup 4 6 7 10)
theorem t176341_ok : checkTreeNode 11 72 12 [5,1,0,4,8,11,3,10,7,2] [] [] t176341 = true := by
  decide +kernel
def t176340 : CertTree := (.conflictDup 0 3 7 9)
theorem t176340_ok : checkTreeNode 11 72 12 [5,1,11,4,8,0,3,10,7,2] [] [] t176340 = true := by
  decide +kernel
def t176339 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176339_ok : checkTreeNode 11 72 12 [5,1,0,4,8,0,3,10,7,2] [11] [] t176339 = true := by
  decide +kernel
def t176338 : CertTree := (.conflictDup 4 6 7 9)
theorem t176338_ok : checkTreeNode 11 72 12 [5,1,0,4,8,10,3,11,7,2] [] [] t176338 = true := by
  decide +kernel
def t176337 : CertTree := (.conflictDup 0 4 4 7)
theorem t176337_ok : checkTreeNode 11 72 12 [5,1,11,4,8,10,3,0,7,2] [] [] t176337 = true := by
  decide +kernel
def t176336 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34618820c2)] [])
theorem t176336_ok : checkTreeNode 11 72 12 [5,1,0,4,8,10,3,0,7,2] [11] [] t176336 = true := by
  decide +kernel
def t176335 : CertTree := (.advance 3 5 t202639)
theorem t176335_ok : checkTreeNode 11 72 12 [5,1,0,4,8,0,3,7,9,2] [] [] t176335 = true := by
  dsimp only [t176335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202639_ok]
  decide +kernel
def t176334 : CertTree := (.advance 3 5 t202638)
theorem t176334_ok : checkTreeNode 11 72 12 [5,1,0,4,8,7,3,0,9,2] [] [] t176334 = true := by
  dsimp only [t176334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202638_ok]
  decide +kernel
def t176333 : CertTree := (.advance 6 8 t202637)
theorem t176333_ok : checkTreeNode 11 72 12 [5,1,0,4,7,0,3,9,8,2] [] [] t176333 = true := by
  dsimp only [t176333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202637_ok]
  decide +kernel
def t176332 : CertTree := (.advance 5 7 t202636)
theorem t176332_ok : checkTreeNode 11 72 12 [5,1,0,4,7,9,3,0,8,2] [] [] t176332 = true := by
  dsimp only [t176332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202636_ok]
  decide +kernel
def t141880 : CertTree := (.branch false t176354 [(2,t176355),(5,t176356),(7,t176357)])
theorem t141880_ok : checkTreeNode 11 72 11 [8,1,0,4,6,0,3,0,5,2] [] [] t141880 = true := by
  dsimp only [t141880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176354_ok,t176355_ok,t176356_ok,t176357_ok]
  decide +kernel
def t141879 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t141879_ok : checkTreeNode 11 72 11 [6,1,0,4,0,10,3,5,9,2] [] [] t141879 = true := by
  decide +kernel
def t141878 : CertTree := (.conflictDup 3 5 7 9)
theorem t141878_ok : checkTreeNode 11 72 11 [6,1,0,4,10,0,3,5,9,2] [] [] t141878 = true := by
  decide +kernel
def t141877 : CertTree := (.conflictDup 1 3 8 10)
theorem t141877_ok : checkTreeNode 11 72 11 [6,1,10,4,0,0,3,5,9,2] [] [] t141877 = true := by
  decide +kernel
def t141876 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141876_ok : checkTreeNode 11 72 11 [6,1,0,4,0,0,3,5,9,2] [10] [] t141876 = true := by
  decide +kernel
def t141875 : CertTree := (.branch false t176351 [(2,t176352),(5,t176353)])
theorem t141875_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,3,5,10,2] [] [] t141875 = true := by
  dsimp only [t141875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176351_ok,t176352_ok,t176353_ok]
  decide +kernel
def t141874 : CertTree := (.conflictDup 3 5 5 7)
theorem t141874_ok : checkTreeNode 11 72 11 [6,1,0,4,9,10,3,5,0,2] [] [] t141874 = true := by
  decide +kernel
def t141873 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t141873_ok : checkTreeNode 11 72 11 [6,1,10,4,9,0,3,5,0,2] [] [] t141873 = true := by
  decide +kernel
def t141872 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141872_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,3,5,0,2] [10] [] t141872 = true := by
  decide +kernel
def t141871 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t141871_ok : checkTreeNode 11 72 11 [6,1,0,4,0,5,3,10,9,2] [] [] t141871 = true := by
  decide +kernel
def t141870 : CertTree := (.advance 8 10 t176350)
theorem t141870_ok : checkTreeNode 11 72 11 [6,1,0,4,10,5,3,0,9,2] [] [] t141870 = true := by
  dsimp only [t141870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176350_ok]
  decide +kernel
def t141869 : CertTree := (.conflictDup 1 3 8 10)
theorem t141869_ok : checkTreeNode 11 72 11 [6,1,10,4,0,5,3,0,9,2] [] [] t141869 = true := by
  decide +kernel
def t141868 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141868_ok : checkTreeNode 11 72 11 [6,1,0,4,0,5,3,0,9,2] [10] [] t141868 = true := by
  decide +kernel
def t141867 : CertTree := (.branch false t176346 [(2,t176347),(5,t176348),(7,t176349)])
theorem t141867_ok : checkTreeNode 11 72 11 [6,1,0,4,5,0,3,0,8,2] [] [] t141867 = true := by
  dsimp only [t141867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176346_ok,t176347_ok,t176348_ok,t176349_ok]
  decide +kernel
def t141866 : CertTree := (.advance 6 8 t176345)
theorem t141866_ok : checkTreeNode 11 72 11 [5,1,0,4,0,10,3,8,7,2] [] [] t141866 = true := by
  dsimp only [t141866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176345_ok]
  decide +kernel
def t141865 : CertTree := (.advance 6 8 t176344)
theorem t141865_ok : checkTreeNode 11 72 11 [5,1,0,4,10,0,3,8,7,2] [] [] t141865 = true := by
  dsimp only [t141865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176344_ok]
  decide +kernel
def t141864 : CertTree := (.conflictDup 1 4 7 9)
theorem t141864_ok : checkTreeNode 11 72 11 [5,1,10,4,0,0,3,8,7,2] [] [] t141864 = true := by
  decide +kernel
def t141863 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141863_ok : checkTreeNode 11 72 11 [5,1,0,4,0,0,3,8,7,2] [10] [] t141863 = true := by
  decide +kernel
def t141862 : CertTree := (.advance 5 7 t176343)
theorem t141862_ok : checkTreeNode 11 72 11 [5,1,0,4,0,8,3,10,7,2] [] [] t141862 = true := by
  dsimp only [t141862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176343_ok]
  decide +kernel
def t141861 : CertTree := (.advance 5 7 t176342)
theorem t141861_ok : checkTreeNode 11 72 11 [5,1,0,4,10,8,3,0,7,2] [] [] t141861 = true := by
  dsimp only [t141861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176342_ok]
  decide +kernel
def t141860 : CertTree := (.conflictDup 1 3 5 7)
theorem t141860_ok : checkTreeNode 11 72 11 [5,1,10,4,0,8,3,0,7,2] [] [] t141860 = true := by
  decide +kernel
def t141859 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141859_ok : checkTreeNode 11 72 11 [5,1,0,4,0,8,3,0,7,2] [10] [] t141859 = true := by
  decide +kernel
def t141858 : CertTree := (.branch false t176339 [(2,t176340),(5,t176341)])
theorem t141858_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,3,10,7,2] [] [] t141858 = true := by
  dsimp only [t141858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176339_ok,t176340_ok,t176341_ok]
  decide +kernel
def t141857 : CertTree := (.branch false t176336 [(2,t176337),(7,t176338)])
theorem t141857_ok : checkTreeNode 11 72 11 [5,1,0,4,8,10,3,0,7,2] [] [] t141857 = true := by
  dsimp only [t141857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176336_ok,t176337_ok,t176338_ok]
  decide +kernel
def t141856 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t141856_ok : checkTreeNode 11 72 11 [5,1,10,4,8,0,3,0,7,2] [] [] t141856 = true := by
  decide +kernel
def t141855 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t141855_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,3,0,7,2] [10] [] t141855 = true := by
  decide +kernel
def t141854 : CertTree := (.advance 8 10 t176335)
theorem t141854_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,3,7,9,2] [] [] t141854 = true := by
  dsimp only [t141854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176335_ok]
  decide +kernel
def t141853 : CertTree := (.advance 8 10 t176334)
theorem t141853_ok : checkTreeNode 11 72 11 [5,1,0,4,8,7,3,0,9,2] [] [] t141853 = true := by
  dsimp only [t141853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176334_ok]
  decide +kernel
def t141852 : CertTree := (.advance 3 5 t176333)
theorem t141852_ok : checkTreeNode 11 72 11 [5,1,0,4,7,0,3,9,8,2] [] [] t141852 = true := by
  dsimp only [t141852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176333_ok]
  decide +kernel
def t141851 : CertTree := (.advance 3 5 t176332)
theorem t141851_ok : checkTreeNode 11 72 11 [5,1,0,4,7,9,3,0,8,2] [] [] t141851 = true := by
  dsimp only [t141851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176332_ok]
  decide +kernel
def t102443 : CertTree := (.advance 3 5 t141880)
theorem t102443_ok : checkTreeNode 11 72 10 [8,1,0,4,6,0,3,0,5,2] [] [] t102443 = true := by
  dsimp only [t102443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141880_ok]
  decide +kernel
def t102442 : CertTree := (.branch false t141876 [(2,t141877),(4,t141878),(5,t141879)])
theorem t102442_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,3,5,9,2] [] [] t102442 = true := by
  dsimp only [t102442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141876_ok,t141877_ok,t141878_ok,t141879_ok]
  decide +kernel
def t102441 : CertTree := (.dual 10000 [(833,p 0x54a4a0524e29262241482c518820c2),(556,p 0x2a525029271a294824418820c2)] [])
theorem t102441_ok : checkTreeNode 11 72 10 [6,1,0,4,0,9,3,5,0,2] [] [] t102441 = true := by
  decide +kernel
def t102440 : CertTree := (.branch false t141872 [(2,t141873),(5,t141874),(8,t141875)])
theorem t102440_ok : checkTreeNode 11 72 10 [6,1,0,4,9,0,3,5,0,2] [] [] t102440 = true := by
  dsimp only [t102440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141872_ok,t141873_ok,t141874_ok,t141875_ok]
  decide +kernel
def t102439 : CertTree := (.dual 10000 [(263,p 0x54a4a0524e5511ca40c51852882942),(1053,p 0x1529281493913c62902946),(789,p 0x29291a294a)] [])
theorem t102439_ok : checkTreeNode 11 72 10 [6,1,9,4,0,0,3,5,0,2] [] [] t102439 = true := by
  decide +kernel
def t102438 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t102438_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,3,5,0,2] [9] [] t102438 = true := by
  decide +kernel
def t102437 : CertTree := (.branch false t141868 [(2,t141869),(4,t141870),(7,t141871)])
theorem t102437_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,3,0,9,2] [] [] t102437 = true := by
  dsimp only [t102437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141868_ok,t141869_ok,t141870_ok,t141871_ok]
  decide +kernel
def t102436 : CertTree := (.dual 6 [(1,p 0x2a525029271e394824418820c2)] [])
theorem t102436_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,3,9,0,2] [] [] t102436 = true := by
  decide +kernel
def t102435 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2)] [])
theorem t102435_ok : checkTreeNode 11 72 10 [6,1,0,4,9,5,3,0,0,2] [] [] t102435 = true := by
  decide +kernel
def t102434 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t102434_ok : checkTreeNode 11 72 10 [6,1,9,4,0,5,3,0,0,2] [] [] t102434 = true := by
  decide +kernel
def t102433 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102433_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,3,0,0,2] [9] [] t102433 = true := by
  decide +kernel
def t102432 : CertTree := (.advance 8 10 t141867)
theorem t102432_ok : checkTreeNode 11 72 10 [6,1,0,4,5,0,3,0,8,2] [] [] t102432 = true := by
  dsimp only [t102432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141867_ok]
  decide +kernel
def t102431 : CertTree := (.branch false t141863 [(2,t141864),(4,t141865),(5,t141866)])
theorem t102431_ok : checkTreeNode 11 72 10 [5,1,0,4,0,0,3,8,7,2] [] [] t102431 = true := by
  dsimp only [t102431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141863_ok,t141864_ok,t141865_ok,t141866_ok]
  decide +kernel
def t102430 : CertTree := (.branch false t141859 [(2,t141860),(4,t141861),(7,t141862)])
theorem t102430_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,3,0,7,2] [] [] t102430 = true := by
  dsimp only [t102430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141859_ok,t141860_ok,t141861_ok,t141862_ok]
  decide +kernel
def t102429 : CertTree := (.branch false t141855 [(2,t141856),(5,t141857),(7,t141858)])
theorem t102429_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,3,0,7,2] [] [] t102429 = true := by
  dsimp only [t102429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141855_ok,t141856_ok,t141857_ok,t141858_ok]
  decide +kernel
def t102428 : CertTree := (.conflictDup 5 7 8 10)
theorem t102428_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,3,7,9,2] [] [] t102428 = true := by
  decide +kernel
def t102427 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102427_ok : checkTreeNode 11 72 10 [5,1,0,4,9,8,3,7,0,2] [] [] t102427 = true := by
  decide +kernel
def t102426 : CertTree := (.conflictDup 1 3 6 8)
theorem t102426_ok : checkTreeNode 11 72 10 [5,1,9,4,0,8,3,7,0,2] [] [] t102426 = true := by
  decide +kernel
def t102425 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102425_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,3,7,0,2] [9] [] t102425 = true := by
  decide +kernel
def t102424 : CertTree := (.advance 6 8 t141854)
theorem t102424_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,3,7,9,2] [] [] t102424 = true := by
  dsimp only [t102424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141854_ok]
  decide +kernel
def t102423 : CertTree := (.conflictDup 3 5 5 7)
theorem t102423_ok : checkTreeNode 11 72 10 [5,1,0,4,8,9,3,7,0,2] [] [] t102423 = true := by
  decide +kernel
def t102422 : CertTree := (.conflictDup 1 3 6 8)
theorem t102422_ok : checkTreeNode 11 72 10 [5,1,9,4,8,0,3,7,0,2] [] [] t102422 = true := by
  decide +kernel
def t102421 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102421_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,3,7,0,2] [9] [] t102421 = true := by
  decide +kernel
def t102420 : CertTree := (.conflictDup 6 8 8 10)
theorem t102420_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,3,8,9,2] [] [] t102420 = true := by
  decide +kernel
def t102419 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102419_ok : checkTreeNode 11 72 10 [5,1,0,4,9,7,3,8,0,2] [] [] t102419 = true := by
  decide +kernel
def t102418 : CertTree := (.conflictDup 1 3 5 7)
theorem t102418_ok : checkTreeNode 11 72 10 [5,1,9,4,0,7,3,8,0,2] [] [] t102418 = true := by
  decide +kernel
def t102417 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102417_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,3,8,0,2] [9] [] t102417 = true := by
  decide +kernel
def t102416 : CertTree := (.advance 5 7 t141853)
theorem t102416_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,3,0,9,2] [] [] t102416 = true := by
  dsimp only [t102416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141853_ok]
  decide +kernel
def t102415 : CertTree := (.conflictDup 3 5 6 8)
theorem t102415_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,3,9,0,2] [] [] t102415 = true := by
  decide +kernel
def t102414 : CertTree := (.conflictDup 1 3 5 7)
theorem t102414_ok : checkTreeNode 11 72 10 [5,1,9,4,8,7,3,0,0,2] [] [] t102414 = true := by
  decide +kernel
def t102413 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102413_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,3,0,0,2] [9] [] t102413 = true := by
  decide +kernel
def t102412 : CertTree := (.advance 8 10 t141852)
theorem t102412_ok : checkTreeNode 11 72 10 [5,1,0,4,7,0,3,9,8,2] [] [] t102412 = true := by
  dsimp only [t102412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141852_ok]
  decide +kernel
def t102411 : CertTree := (.advance 8 10 t141851)
theorem t102411_ok : checkTreeNode 11 72 10 [5,1,0,4,7,9,3,0,8,2] [] [] t102411 = true := by
  dsimp only [t102411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141851_ok]
  decide +kernel
def t102410 : CertTree := (.conflictDup 1 3 8 10)
theorem t102410_ok : checkTreeNode 11 72 10 [5,1,9,4,7,0,3,0,8,2] [] [] t102410 = true := by
  decide +kernel
def t102409 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t102409_ok : checkTreeNode 11 72 10 [5,1,0,4,7,0,3,0,8,2] [9] [] t102409 = true := by
  decide +kernel
def t63319 : CertTree := (.dual 9 [(1,p 0x88e628631058a3107),(1,p 0x3c63143863105),(2,p 0x5)] [])
theorem t63319_ok : checkTreeNode 11 72 9 [0,1,0,4,6,0,3,8,5,2] [] [] t63319 = true := by
  decide +kernel
def t63318 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63318_ok : checkTreeNode 11 72 9 [0,1,0,4,6,8,3,0,5,2] [] [] t63318 = true := by
  decide +kernel
def t63317 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63317_ok : checkTreeNode 11 72 9 [0,1,8,4,6,0,3,0,5,2] [] [] t63317 = true := by
  decide +kernel
def t63316 : CertTree := (.advance 0 2 t102443)
theorem t63316_ok : checkTreeNode 11 72 9 [8,1,0,4,6,0,3,0,5,2] [] [] t63316 = true := by
  dsimp only [t63316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102443_ok]
  decide +kernel
def t63315 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63315_ok : checkTreeNode 11 72 9 [0,1,0,4,6,0,3,0,5,2] [8] [] t63315 = true := by
  decide +kernel
def t63314 : CertTree := (.branch false t102438 [(2,t102439),(4,t102440),(5,t102441),(8,t102442)])
theorem t63314_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,3,5,0,2] [] [] t63314 = true := by
  dsimp only [t63314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102438_ok,t102439_ok,t102440_ok,t102441_ok,t102442_ok]
  decide +kernel
def t63313 : CertTree := (.branch false t102433 [(2,t102434),(4,t102435),(7,t102436),(8,t102437)])
theorem t63313_ok : checkTreeNode 11 72 9 [6,1,0,4,0,5,3,0,0,2] [] [] t63313 = true := by
  dsimp only [t63313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102433_ok,t102434_ok,t102435_ok,t102436_ok,t102437_ok]
  decide +kernel
def t63312 : CertTree := (.advance 3 5 t102432)
theorem t63312_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,3,0,8,2] [] [] t63312 = true := by
  dsimp only [t63312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102432_ok]
  decide +kernel
def t63311 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44831439882c518820c2),(1,p 0x5252)] [])
theorem t63311_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,3,8,0,2] [] [] t63311 = true := by
  decide +kernel
def t63310 : CertTree := (.dual 9997 [(476,p 0x555290714830941442083c718828c2),(476,p 0x2aa948389418420a2c518820c2),(2381,p 0x4a52)] [])
theorem t63310_ok : checkTreeNode 11 72 9 [6,1,0,4,5,8,3,0,0,2] [] [] t63310 = true := by
  decide +kernel
def t63309 : CertTree := (.conflictDup 1 3 3 5)
theorem t63309_ok : checkTreeNode 11 72 9 [6,1,8,4,5,0,3,0,0,2] [] [] t63309 = true := by
  decide +kernel
def t63308 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t63308_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,3,0,0,2] [8] [] t63308 = true := by
  decide +kernel
def t63307 : CertTree := (.advance 8 10 t102431)
theorem t63307_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,3,8,7,2] [] [] t63307 = true := by
  dsimp only [t63307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102431_ok]
  decide +kernel
def t63306 : CertTree := (.advance 8 10 t102430)
theorem t63306_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,3,0,7,2] [] [] t63306 = true := by
  dsimp only [t63306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102430_ok]
  decide +kernel
def t63305 : CertTree := (.advance 8 10 t102429)
theorem t63305_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,3,0,7,2] [] [] t63305 = true := by
  dsimp only [t63305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102429_ok]
  decide +kernel
def t63304 : CertTree := (.conflictDup 1 3 8 10)
theorem t63304_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,3,0,7,2] [] [] t63304 = true := by
  decide +kernel
def t63303 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t63303_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,3,0,7,2] [8] [] t63303 = true := by
  decide +kernel
def t63302 : CertTree := (.conflictDup 6 8 8 10)
theorem t63302_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,3,7,8,2] [] [] t63302 = true := by
  decide +kernel
def t63301 : CertTree := (.branch false t102425 [(2,t102426),(4,t102427),(8,t102428)])
theorem t63301_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,3,7,0,2] [] [] t63301 = true := by
  dsimp only [t63301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102425_ok,t102426_ok,t102427_ok,t102428_ok]
  decide +kernel
def t63300 : CertTree := (.branch false t102421 [(2,t102422),(5,t102423),(8,t102424)])
theorem t63300_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,3,7,0,2] [] [] t63300 = true := by
  dsimp only [t63300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102421_ok,t102422_ok,t102423_ok,t102424_ok]
  decide +kernel
def t63299 : CertTree := (.dual 10000 [(833,p 0x2a525029272278a520528c2944),(834,p 0x29291e314a),(1666,p 0x29291a294a),(1667,p 0x1a294a)] [])
theorem t63299_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,3,7,0,2] [] [] t63299 = true := by
  decide +kernel
def t63298 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t63298_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,3,7,0,2] [8] [] t63298 = true := by
  decide +kernel
def t63297 : CertTree := (.conflictDup 5 7 8 10)
theorem t63297_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,3,0,8,2] [] [] t63297 = true := by
  decide +kernel
def t63296 : CertTree := (.branch false t102417 [(2,t102418),(4,t102419),(8,t102420)])
theorem t63296_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,3,8,0,2] [] [] t63296 = true := by
  dsimp only [t63296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102417_ok,t102418_ok,t102419_ok,t102420_ok]
  decide +kernel
def t63295 : CertTree := (.branch false t102413 [(2,t102414),(7,t102415),(8,t102416)])
theorem t63295_ok : checkTreeNode 11 72 9 [5,1,0,4,8,7,3,0,0,2] [] [] t63295 = true := by
  dsimp only [t63295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102413_ok,t102414_ok,t102415_ok,t102416_ok]
  decide +kernel
def t63294 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t63294_ok : checkTreeNode 11 72 9 [5,1,8,4,0,7,3,0,0,2] [] [] t63294 = true := by
  decide +kernel
def t63293 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t63293_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,3,0,0,2] [8] [] t63293 = true := by
  decide +kernel
def t63292 : CertTree := (.branch false t102409 [(2,t102410),(5,t102411),(7,t102412)])
theorem t63292_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,3,0,8,2] [] [] t63292 = true := by
  dsimp only [t63292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102409_ok,t102410_ok,t102411_ok,t102412_ok]
  decide +kernel
def t63291 : CertTree := (.conflictDup 3 5 6 8)
theorem t63291_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,3,8,0,2] [] [] t63291 = true := by
  decide +kernel
def t63290 : CertTree := (.conflictDup 3 5 5 7)
theorem t63290_ok : checkTreeNode 11 72 9 [5,1,0,4,7,8,3,0,0,2] [] [] t63290 = true := by
  decide +kernel
def t63289 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t63289_ok : checkTreeNode 11 72 9 [5,1,8,4,7,0,3,0,0,2] [] [] t63289 = true := by
  decide +kernel
def t63288 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t63288_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,3,0,0,2] [8] [] t63288 = true := by
  decide +kernel
def t32313 : CertTree := (.branch false t63315 [(0,t63316),(2,t63317),(5,t63318),(7,t63319)])
theorem t32313_ok : checkTreeNode 11 72 8 [0,1,0,4,6,0,3,0,5,2] [] [] t32313 = true := by
  dsimp only [t32313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63315_ok,t63316_ok,t63317_ok,t63318_ok,t63319_ok]
  decide +kernel
def t32312 : CertTree := (.advance 6 8 t63314)
theorem t32312_ok : checkTreeNode 11 72 8 [6,1,0,4,0,0,3,5,0,2] [] [] t32312 = true := by
  dsimp only [t32312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63314_ok]
  decide +kernel
def t32311 : CertTree := (.advance 5 7 t63313)
theorem t32311_ok : checkTreeNode 11 72 8 [6,1,0,4,0,5,3,0,0,2] [] [] t32311 = true := by
  dsimp only [t32311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63313_ok]
  decide +kernel
def t32310 : CertTree := (.branch false t63308 [(2,t63309),(5,t63310),(7,t63311),(8,t63312)])
theorem t32310_ok : checkTreeNode 11 72 8 [6,1,0,4,5,0,3,0,0,2] [] [] t32310 = true := by
  dsimp only [t32310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63308_ok,t63309_ok,t63310_ok,t63311_ok,t63312_ok]
  decide +kernel
def t32309 : CertTree := (.branch false t63303 [(2,t63304),(4,t63305),(5,t63306),(7,t63307)])
theorem t32309_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,3,0,7,2] [] [] t32309 = true := by
  dsimp only [t32309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63303_ok,t63304_ok,t63305_ok,t63306_ok,t63307_ok]
  decide +kernel
def t32308 : CertTree := (.branch false t63298 [(2,t63299),(4,t63300),(5,t63301),(8,t63302)])
theorem t32308_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,3,7,0,2] [] [] t32308 = true := by
  dsimp only [t32308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63298_ok,t63299_ok,t63300_ok,t63301_ok,t63302_ok]
  decide +kernel
def t32307 : CertTree := (.branch false t63293 [(2,t63294),(4,t63295),(7,t63296),(8,t63297)])
theorem t32307_ok : checkTreeNode 11 72 8 [5,1,0,4,0,7,3,0,0,2] [] [] t32307 = true := by
  dsimp only [t32307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63293_ok,t63294_ok,t63295_ok,t63296_ok,t63297_ok]
  decide +kernel
def t32306 : CertTree := (.branch false t63288 [(2,t63289),(5,t63290),(7,t63291),(8,t63292)])
theorem t32306_ok : checkTreeNode 11 72 8 [5,1,0,4,7,0,3,0,0,2] [] [] t32306 = true := by
  dsimp only [t32306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63288_ok,t63289_ok,t63290_ok,t63291_ok,t63292_ok]
  decide +kernel
def t32305 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t32305_ok : checkTreeNode 11 72 8 [5,1,7,4,0,0,3,0,0,2] [] [] t32305 = true := by
  decide +kernel
def t32304 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t32304_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,3,0,0,2] [7] [] t32304 = true := by
  decide +kernel
def t13660 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t13660_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,3,6,5,2] [] [] t13660 = true := by
  decide +kernel
def t13659 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t13659_ok : checkTreeNode 11 72 7 [0,1,0,4,0,6,3,0,5,2] [] [] t13659 = true := by
  decide +kernel
def t13658 : CertTree := (.advance 8 10 t32313)
theorem t13658_ok : checkTreeNode 11 72 7 [0,1,0,4,6,0,3,0,5,2] [] [] t13658 = true := by
  dsimp only [t13658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32313_ok]
  decide +kernel
def t13657 : CertTree := (.conflictDup 1 3 8 10)
theorem t13657_ok : checkTreeNode 11 72 7 [0,1,6,4,0,0,3,0,5,2] [] [] t13657 = true := by
  decide +kernel
def t13656 : CertTree := (.conflictDup 0 2 8 10)
theorem t13656_ok : checkTreeNode 11 72 7 [6,1,0,4,0,0,3,0,5,2] [] [] t13656 = true := by
  decide +kernel
def t13655 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t13655_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,3,0,5,2] [6] [] t13655 = true := by
  decide +kernel
def t13654 : CertTree := (.conflictDup 6 8 8 10)
theorem t13654_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,3,5,6,2] [] [] t13654 = true := by
  decide +kernel
def t13653 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13653_ok : checkTreeNode 11 72 7 [0,1,0,4,0,6,3,5,0,2] [] [] t13653 = true := by
  decide +kernel
def t13652 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13652_ok : checkTreeNode 11 72 7 [0,1,0,4,6,0,3,5,0,2] [] [] t13652 = true := by
  decide +kernel
def t13651 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a30a510b),(2,p 0x54a4a0524e44f18a40a5189),(2,p 0x1529281e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t13651_ok : checkTreeNode 11 72 7 [0,1,6,4,0,0,3,5,0,2] [] [] t13651 = true := by
  decide +kernel
def t13650 : CertTree := (.advance 0 2 t32312)
theorem t13650_ok : checkTreeNode 11 72 7 [6,1,0,4,0,0,3,5,0,2] [] [] t13650 = true := by
  dsimp only [t13650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32312_ok]
  decide +kernel
def t13649 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t13649_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,3,5,0,2] [6] [] t13649 = true := by
  decide +kernel
def t13648 : CertTree := (.conflictDup 5 7 8 10)
theorem t13648_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,3,0,6,2] [] [] t13648 = true := by
  decide +kernel
def t13647 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13647_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,3,6,0,2] [] [] t13647 = true := by
  decide +kernel
def t13646 : CertTree := (.dual 10002 [(565,p 0x555290714830a41478e310b),(218,p 0x55529071483084144883107),(521,p 0x1544841c3863107),(783,p 0x149485)] [])
theorem t13646_ok : checkTreeNode 11 72 7 [0,1,0,4,6,5,3,0,0,2] [] [] t13646 = true := by
  decide +kernel
def t13645 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a30a510b),(2,p 0x555290710830f18a40a5189),(2,p 0x54a42068a5207),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13645_ok : checkTreeNode 11 72 7 [0,1,6,4,0,5,3,0,0,2] [] [] t13645 = true := by
  decide +kernel
def t13644 : CertTree := (.advance 0 2 t32311)
theorem t13644_ok : checkTreeNode 11 72 7 [6,1,0,4,0,5,3,0,0,2] [] [] t13644 = true := by
  dsimp only [t13644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32311_ok]
  decide +kernel
def t13643 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13643_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,3,0,0,2] [6] [] t13643 = true := by
  decide +kernel
def t13642 : CertTree := (.dual 10003 [(1429,p 0x54a41c88e628731058a3107),(2857,p 0x5)] [])
theorem t13642_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,3,0,6,2] [] [] t13642 = true := by
  decide +kernel
def t13641 : CertTree := (.conflictDup 3 5 6 8)
theorem t13641_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,3,6,0,2] [] [] t13641 = true := by
  decide +kernel
def t13640 : CertTree := (.conflictDup 3 5 5 7)
theorem t13640_ok : checkTreeNode 11 72 7 [0,1,0,4,5,6,3,0,0,2] [] [] t13640 = true := by
  decide +kernel
def t13639 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13639_ok : checkTreeNode 11 72 7 [0,1,6,4,5,0,3,0,0,2] [] [] t13639 = true := by
  decide +kernel
def t13638 : CertTree := (.advance 0 2 t32310)
theorem t13638_ok : checkTreeNode 11 72 7 [6,1,0,4,5,0,3,0,0,2] [] [] t13638 = true := by
  dsimp only [t13638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32310_ok]
  decide +kernel
def t13637 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731068a310b),(2,p 0x1554a41c88e62863105883109),(2,p 0x2a52103c63143863107),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13637_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,3,0,0,2] [6] [] t13637 = true := by
  decide +kernel
def t13636 : CertTree := (.branch false t32304 [(2,t32305),(4,t32306),(5,t32307),(7,t32308),(8,t32309)])
theorem t13636_ok : checkTreeNode 11 72 7 [5,1,0,4,0,0,3,0,0,2] [] [] t13636 = true := by
  dsimp only [t13636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32304_ok,t32305_ok,t32306_ok,t32307_ok,t32308_ok,t32309_ok]
  decide +kernel
def t4450 : CertTree := (.branch false t13655 [(0,t13656),(2,t13657),(4,t13658),(5,t13659),(7,t13660)])
theorem t4450_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,3,0,5,2] [] [] t4450 = true := by
  dsimp only [t4450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13655_ok,t13656_ok,t13657_ok,t13658_ok,t13659_ok,t13660_ok]
  decide +kernel
def t4449 : CertTree := (.branch false t13649 [(0,t13650),(2,t13651),(4,t13652),(5,t13653),(8,t13654)])
theorem t4449_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,3,5,0,2] [] [] t4449 = true := by
  dsimp only [t4449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13649_ok,t13650_ok,t13651_ok,t13652_ok,t13653_ok,t13654_ok]
  decide +kernel
def t4448 : CertTree := (.branch false t13643 [(0,t13644),(2,t13645),(4,t13646),(7,t13647),(8,t13648)])
theorem t4448_ok : checkTreeNode 11 72 6 [0,1,0,4,0,5,3,0,0,2] [] [] t4448 = true := by
  dsimp only [t4448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13643_ok,t13644_ok,t13645_ok,t13646_ok,t13647_ok,t13648_ok]
  decide +kernel
def t4447 : CertTree := (.branch false t13637 [(0,t13638),(2,t13639),(5,t13640),(7,t13641),(8,t13642)])
theorem t4447_ok : checkTreeNode 11 72 6 [0,1,0,4,5,0,3,0,0,2] [] [] t4447 = true := by
  dsimp only [t4447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13637_ok,t13638_ok,t13639_ok,t13640_ok,t13641_ok,t13642_ok]
  decide +kernel
def t4446 : CertTree := (.dual 10000 [(294,p 0x1554a41c8a2314818a30c510b),(588,p 0x1554941c89e294814a30a5109),(589,p 0x1554841c78c5287),(294,p 0x1544841c78c5287),(294,p 0x54842078c5287),(882,p 0x54842068a5287)] [])
theorem t4446_ok : checkTreeNode 11 72 6 [0,1,5,4,0,0,3,0,0,2] [] [] t4446 = true := by
  decide +kernel
def t4445 : CertTree := (.advance 0 2 t13636)
theorem t4445_ok : checkTreeNode 11 72 6 [5,1,0,4,0,0,3,0,0,2] [] [] t4445 = true := by
  dsimp only [t4445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13636_ok]
  decide +kernel
def t4444 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t4444_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,3,0,0,2] [5] [] t4444 = true := by
  decide +kernel
def t1115 : CertTree := (.branch false t4444 [(0,t4445),(2,t4446),(4,t4447),(5,t4448),(7,t4449),(8,t4450)])
theorem t1115_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,3,0,0,2] [] [] t1115 = true := by
  dsimp only [t1115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4444_ok,t4445_ok,t4446_ok,t4447_ok,t4448_ok,t4449_ok,t4450_ok]
  decide +kernel
end Pure11L72
