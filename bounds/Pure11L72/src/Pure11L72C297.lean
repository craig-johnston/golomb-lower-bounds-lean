import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228158 : CertTree := (.conflictDup 0 4 6 8)
theorem t228158_ok : checkTreeNode 11 72 16 [6,2,11,1,0,4,5,15,7,3] [] [] t228158 = true := by
  decide +kernel
def t228157 : CertTree := (.conflictDup 0 3 4 6)
theorem t228157_ok : checkTreeNode 11 72 16 [6,2,11,1,15,4,5,0,7,3] [] [] t228157 = true := by
  decide +kernel
def t228156 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t228156_ok : checkTreeNode 11 72 16 [6,2,11,1,0,4,5,0,7,3] [15] [] t228156 = true := by
  decide +kernel
def t228151 : CertTree := (.conflictDup 2 4 7 10)
theorem t228151_ok : checkTreeNode 11 72 16 [6,2,15,1,10,13,5,9,3,4] [] [] t228151 = true := by
  decide +kernel
def t228150 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228150_ok : checkTreeNode 11 72 16 [6,2,0,1,10,13,5,9,3,4] [15] [] t228150 = true := by
  decide +kernel
def t225157 : CertTree := (.branch false t228156 [(4,t228157),(7,t228158)])
theorem t225157_ok : checkTreeNode 11 72 15 [6,2,11,1,0,4,5,0,7,3] [] [] t225157 = true := by
  dsimp only [t225157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228156_ok,t228157_ok,t228158_ok]
  decide +kernel
def t225147 : CertTree := (.branch false t228150 [(2,t228151)])
theorem t225147_ok : checkTreeNode 11 72 15 [6,2,0,1,10,13,5,9,3,4] [] [] t225147 = true := by
  dsimp only [t225147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228150_ok,t228151_ok]
  decide +kernel
def t218693 : CertTree := (.advance 1 4 t225157)
theorem t218693_ok : checkTreeNode 11 72 14 [6,2,11,1,0,4,5,0,7,3] [] [] t218693 = true := by
  dsimp only [t218693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225157_ok]
  decide +kernel
def t218692 : CertTree := (.conflictDup 4 7 7 10)
theorem t218692_ok : checkTreeNode 11 72 14 [5,2,0,1,10,4,8,13,6,3] [] [] t218692 = true := by
  decide +kernel
def t218691 : CertTree := (.conflictDup 2 4 4 6)
theorem t218691_ok : checkTreeNode 11 72 14 [5,2,13,1,10,4,8,0,6,3] [] [] t218691 = true := by
  decide +kernel
def t218690 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218690_ok : checkTreeNode 11 72 14 [5,2,0,1,10,4,8,0,6,3] [13] [] t218690 = true := by
  decide +kernel
def t218653 : CertTree := (.advance 6 8 t225147)
theorem t218653_ok : checkTreeNode 11 72 14 [6,2,0,1,10,13,5,9,3,4] [] [] t218653 = true := by
  dsimp only [t218653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225147_ok]
  decide +kernel
def t218652 : CertTree := (.conflictDup 1 4 7 10)
theorem t218652_ok : checkTreeNode 11 72 14 [6,2,13,1,10,0,5,9,3,4] [] [] t218652 = true := by
  decide +kernel
def t218651 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218651_ok : checkTreeNode 11 72 14 [6,2,0,1,10,0,5,9,3,4] [13] [] t218651 = true := by
  decide +kernel
def t218650 : CertTree := (.conflictDup 2 4 7 9)
theorem t218650_ok : checkTreeNode 11 72 14 [6,2,13,1,9,12,5,11,3,4] [] [] t218650 = true := by
  decide +kernel
def t218649 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218649_ok : checkTreeNode 11 72 14 [6,2,0,1,9,12,5,11,3,4] [13] [] t218649 = true := by
  decide +kernel
def t204710 : CertTree := (.advance 1 3 t218693)
theorem t204710_ok : checkTreeNode 11 72 13 [6,2,11,1,0,4,5,0,7,3] [] [] t204710 = true := by
  dsimp only [t204710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218693_ok]
  decide +kernel
def t204709 : CertTree := (.branch false t218690 [(2,t218691),(7,t218692)])
theorem t204709_ok : checkTreeNode 11 72 13 [5,2,0,1,10,4,8,0,6,3] [] [] t204709 = true := by
  dsimp only [t204709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218690_ok,t218691_ok,t218692_ok]
  decide +kernel
def t204666 : CertTree := (.branch false t218651 [(2,t218652),(5,t218653)])
theorem t204666_ok : checkTreeNode 11 72 13 [6,2,0,1,10,0,5,9,3,4] [] [] t204666 = true := by
  dsimp only [t204666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218651_ok,t218652_ok,t218653_ok]
  decide +kernel
def t204665 : CertTree := (.conflictDup 4 6 7 10)
theorem t204665_ok : checkTreeNode 11 72 13 [6,2,0,1,10,9,5,12,3,4] [] [] t204665 = true := by
  decide +kernel
def t204664 : CertTree := (.conflictDup 1 3 5 7)
theorem t204664_ok : checkTreeNode 11 72 13 [6,2,12,1,10,9,5,0,3,4] [] [] t204664 = true := by
  decide +kernel
def t204663 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204663_ok : checkTreeNode 11 72 13 [6,2,0,1,10,9,5,0,3,4] [12] [] t204663 = true := by
  decide +kernel
def t204662 : CertTree := (.branch false t218649 [(2,t218650)])
theorem t204662_ok : checkTreeNode 11 72 13 [6,2,0,1,9,12,5,11,3,4] [] [] t204662 = true := by
  dsimp only [t204662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218649_ok,t218650_ok]
  decide +kernel
def t204661 : CertTree := (.conflictDup 1 3 7 9)
theorem t204661_ok : checkTreeNode 11 72 13 [6,2,12,1,9,0,5,11,3,4] [] [] t204661 = true := by
  decide +kernel
def t204660 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204660_ok : checkTreeNode 11 72 13 [6,2,0,1,9,0,5,11,3,4] [12] [] t204660 = true := by
  decide +kernel
def t204659 : CertTree := (.conflictDup 4 6 6 9)
theorem t204659_ok : checkTreeNode 11 72 13 [6,2,0,1,9,11,5,12,3,4] [] [] t204659 = true := by
  decide +kernel
def t204658 : CertTree := (.conflictDup 0 3 4 6)
theorem t204658_ok : checkTreeNode 11 72 13 [6,2,12,1,9,11,5,0,3,4] [] [] t204658 = true := by
  decide +kernel
def t204657 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204657_ok : checkTreeNode 11 72 13 [6,2,0,1,9,11,5,0,3,4] [12] [] t204657 = true := by
  decide +kernel
def t204656 : CertTree := (.conflictDup 4 6 7 9)
theorem t204656_ok : checkTreeNode 11 72 13 [6,2,0,1,10,5,9,12,3,4] [] [] t204656 = true := by
  decide +kernel
def t204655 : CertTree := (.conflictDup 1 3 5 7)
theorem t204655_ok : checkTreeNode 11 72 13 [6,2,12,1,10,5,9,0,3,4] [] [] t204655 = true := by
  decide +kernel
def t204654 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204654_ok : checkTreeNode 11 72 13 [6,2,0,1,10,5,9,0,3,4] [12] [] t204654 = true := by
  decide +kernel
def t204653 : CertTree := (.conflictDup 3 6 7 9)
theorem t204653_ok : checkTreeNode 11 72 13 [6,2,0,1,9,5,11,12,3,4] [] [] t204653 = true := by
  decide +kernel
def t204652 : CertTree := (.conflictDup 1 3 4 6)
theorem t204652_ok : checkTreeNode 11 72 13 [6,2,12,1,9,5,11,0,3,4] [] [] t204652 = true := by
  decide +kernel
def t204651 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204651_ok : checkTreeNode 11 72 13 [6,2,0,1,9,5,11,0,3,4] [12] [] t204651 = true := by
  decide +kernel
def t179477 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t179477_ok : checkTreeNode 11 72 12 [6,2,0,1,0,4,5,11,7,3] [] [] t179477 = true := by
  decide +kernel
def t179476 : CertTree := (.dual 4999 [(268,p 0x15290714830a41452083c718830c2),(89,p 0x15290714830841442083c718830c2)] [])
theorem t179476_ok : checkTreeNode 11 72 12 [6,2,0,1,11,4,5,0,7,3] [] [] t179476 = true := by
  decide +kernel
def t179475 : CertTree := (.advance 2 4 t204710)
theorem t179475_ok : checkTreeNode 11 72 12 [6,2,11,1,0,4,5,0,7,3] [] [] t179475 = true := by
  dsimp only [t179475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204710_ok]
  decide +kernel
def t179474 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t179474_ok : checkTreeNode 11 72 12 [6,2,0,1,0,4,5,0,7,3] [11] [] t179474 = true := by
  decide +kernel
def t179473 : CertTree := (.conflictDup 3 6 7 9)
theorem t179473_ok : checkTreeNode 11 72 12 [5,2,0,1,11,4,8,10,6,3] [] [] t179473 = true := by
  decide +kernel
def t179472 : CertTree := (.conflictDup 0 4 7 10)
theorem t179472_ok : checkTreeNode 11 72 12 [5,2,11,1,0,4,8,10,6,3] [] [] t179472 = true := by
  decide +kernel
def t179471 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179471_ok : checkTreeNode 11 72 12 [5,2,0,1,0,4,8,10,6,3] [11] [] t179471 = true := by
  decide +kernel
def t179470 : CertTree := (.advance 5 7 t204709)
theorem t179470_ok : checkTreeNode 11 72 12 [5,2,0,1,10,4,8,0,6,3] [] [] t179470 = true := by
  dsimp only [t179470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204709_ok]
  decide +kernel
def t179367 : CertTree := (.advance 7 9 t204666)
theorem t179367_ok : checkTreeNode 11 72 12 [6,2,0,1,10,0,5,9,3,4] [] [] t179367 = true := by
  dsimp only [t179367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204666_ok]
  decide +kernel
def t179366 : CertTree := (.branch false t204663 [(2,t204664),(7,t204665)])
theorem t179366_ok : checkTreeNode 11 72 12 [6,2,0,1,10,9,5,0,3,4] [] [] t179366 = true := by
  dsimp only [t179366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204663_ok,t204664_ok,t204665_ok]
  decide +kernel
def t179365 : CertTree := (.branch false t204660 [(2,t204661),(5,t204662)])
theorem t179365_ok : checkTreeNode 11 72 12 [6,2,0,1,9,0,5,11,3,4] [] [] t179365 = true := by
  dsimp only [t179365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204660_ok,t204661_ok,t204662_ok]
  decide +kernel
def t179364 : CertTree := (.branch false t204657 [(2,t204658),(7,t204659)])
theorem t179364_ok : checkTreeNode 11 72 12 [6,2,0,1,9,11,5,0,3,4] [] [] t179364 = true := by
  dsimp only [t179364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204657_ok,t204658_ok,t204659_ok]
  decide +kernel
def t179363 : CertTree := (.dual 5 [(1,p 0x54941c398c),(3,p 0x318c)] [])
theorem t179363_ok : checkTreeNode 11 72 12 [6,2,11,1,9,0,5,0,3,4] [] [] t179363 = true := by
  decide +kernel
def t179362 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179362_ok : checkTreeNode 11 72 12 [6,2,0,1,9,0,5,0,3,4] [11] [] t179362 = true := by
  decide +kernel
def t179361 : CertTree := (.conflictDup 4 6 7 10)
theorem t179361_ok : checkTreeNode 11 72 12 [6,2,0,1,11,5,10,9,3,4] [] [] t179361 = true := by
  decide +kernel
def t179360 : CertTree := (.conflictDup 2 4 7 9)
theorem t179360_ok : checkTreeNode 11 72 12 [6,2,11,1,0,5,10,9,3,4] [] [] t179360 = true := by
  decide +kernel
def t179359 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179359_ok : checkTreeNode 11 72 12 [6,2,0,1,0,5,10,9,3,4] [11] [] t179359 = true := by
  decide +kernel
def t179358 : CertTree := (.conflictDup 3 6 7 10)
theorem t179358_ok : checkTreeNode 11 72 12 [6,2,0,1,11,5,9,10,3,4] [] [] t179358 = true := by
  decide +kernel
def t179357 : CertTree := (.conflictDup 1 3 7 9)
theorem t179357_ok : checkTreeNode 11 72 12 [6,2,11,1,0,5,9,10,3,4] [] [] t179357 = true := by
  decide +kernel
def t179356 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179356_ok : checkTreeNode 11 72 12 [6,2,0,1,0,5,9,10,3,4] [11] [] t179356 = true := by
  decide +kernel
def t179355 : CertTree := (.branch false t204654 [(2,t204655),(7,t204656)])
theorem t179355_ok : checkTreeNode 11 72 12 [6,2,0,1,10,5,9,0,3,4] [] [] t179355 = true := by
  dsimp only [t179355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204654_ok,t204655_ok,t204656_ok]
  decide +kernel
def t179354 : CertTree := (.conflictDup 4 6 7 9)
theorem t179354_ok : checkTreeNode 11 72 12 [6,2,0,1,9,5,0,11,3,4] [] [] t179354 = true := by
  decide +kernel
def t179353 : CertTree := (.branch false t204651 [(2,t204652),(7,t204653)])
theorem t179353_ok : checkTreeNode 11 72 12 [6,2,0,1,9,5,11,0,3,4] [] [] t179353 = true := by
  dsimp only [t179353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204651_ok,t204652_ok,t204653_ok]
  decide +kernel
def t179352 : CertTree := (.conflictDup 1 4 4 6)
theorem t179352_ok : checkTreeNode 11 72 12 [6,2,11,1,9,5,0,0,3,4] [] [] t179352 = true := by
  decide +kernel
def t179351 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179351_ok : checkTreeNode 11 72 12 [6,2,0,1,9,5,0,0,3,4] [11] [] t179351 = true := by
  decide +kernel
def t145665 : CertTree := (.conflictDup 5 7 7 10)
theorem t145665_ok : checkTreeNode 11 72 11 [7,2,0,1,0,4,10,6,5,3] [] [] t145665 = true := by
  decide +kernel
def t145664 : CertTree := (.conflictDup 4 6 7 10)
theorem t145664_ok : checkTreeNode 11 72 11 [7,2,0,1,10,4,0,6,5,3] [] [] t145664 = true := by
  decide +kernel
def t145663 : CertTree := (.conflictDup 2 4 7 9)
theorem t145663_ok : checkTreeNode 11 72 11 [7,2,10,1,0,4,0,6,5,3] [] [] t145663 = true := by
  decide +kernel
def t145662 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145662_ok : checkTreeNode 11 72 11 [7,2,0,1,0,4,0,6,5,3] [10] [] t145662 = true := by
  decide +kernel
def t145661 : CertTree := (.branch false t179474 [(2,t179475),(4,t179476),(7,t179477)])
theorem t145661_ok : checkTreeNode 11 72 11 [6,2,0,1,0,4,5,0,7,3] [] [] t145661 = true := by
  dsimp only [t145661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179474_ok,t179475_ok,t179476_ok,t179477_ok]
  decide +kernel
def t145660 : CertTree := (.conflictDup 5 7 7 9)
theorem t145660_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,10,8,6,3] [] [] t145660 = true := by
  decide +kernel
def t145659 : CertTree := (.conflictDup 4 6 7 9)
theorem t145659_ok : checkTreeNode 11 72 11 [5,2,0,1,10,4,0,8,6,3] [] [] t145659 = true := by
  decide +kernel
def t145658 : CertTree := (.conflictDup 0 3 7 10)
theorem t145658_ok : checkTreeNode 11 72 11 [5,2,10,1,0,4,0,8,6,3] [] [] t145658 = true := by
  decide +kernel
def t145657 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145657_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,0,8,6,3] [10] [] t145657 = true := by
  decide +kernel
def t145656 : CertTree := (.branch false t179471 [(2,t179472),(4,t179473)])
theorem t145656_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,8,10,6,3] [] [] t145656 = true := by
  dsimp only [t145656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179471_ok,t179472_ok,t179473_ok]
  decide +kernel
def t145655 : CertTree := (.advance 3 5 t179470)
theorem t145655_ok : checkTreeNode 11 72 11 [5,2,0,1,10,4,8,0,6,3] [] [] t145655 = true := by
  dsimp only [t145655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179470_ok]
  decide +kernel
def t145654 : CertTree := (.conflictDup 1 3 5 7)
theorem t145654_ok : checkTreeNode 11 72 11 [5,2,10,1,0,4,8,0,6,3] [] [] t145654 = true := by
  decide +kernel
def t145653 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145653_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,8,0,6,3] [10] [] t145653 = true := by
  decide +kernel
def t145652 : CertTree := (.conflictDup 3 5 8 10)
theorem t145652_ok : checkTreeNode 11 72 11 [5,2,0,1,10,4,9,6,8,3] [] [] t145652 = true := by
  decide +kernel
def t145651 : CertTree := (.conflictDup 2 4 8 10)
theorem t145651_ok : checkTreeNode 11 72 11 [5,2,10,1,0,4,9,6,8,3] [] [] t145651 = true := by
  decide +kernel
def t145650 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145650_ok : checkTreeNode 11 72 11 [5,2,0,1,0,4,9,6,8,3] [10] [] t145650 = true := by
  decide +kernel
def t145543 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t145543_ok : checkTreeNode 11 72 11 [6,2,0,1,0,10,5,9,3,4] [] [] t145543 = true := by
  decide +kernel
def t145542 : CertTree := (.advance 3 5 t179367)
theorem t145542_ok : checkTreeNode 11 72 11 [6,2,0,1,10,0,5,9,3,4] [] [] t145542 = true := by
  dsimp only [t145542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179367_ok]
  decide +kernel
def t145541 : CertTree := (.conflictDup 1 3 7 9)
theorem t145541_ok : checkTreeNode 11 72 11 [6,2,10,1,0,0,5,9,3,4] [] [] t145541 = true := by
  decide +kernel
def t145540 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145540_ok : checkTreeNode 11 72 11 [6,2,0,1,0,0,5,9,3,4] [10] [] t145540 = true := by
  decide +kernel
def t145539 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t145539_ok : checkTreeNode 11 72 11 [6,2,0,1,0,9,5,10,3,4] [] [] t145539 = true := by
  decide +kernel
def t145538 : CertTree := (.advance 3 5 t179366)
theorem t145538_ok : checkTreeNode 11 72 11 [6,2,0,1,10,9,5,0,3,4] [] [] t145538 = true := by
  dsimp only [t145538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179366_ok]
  decide +kernel
def t145537 : CertTree := (.dual 10001 [(1667,p 0x152107162948),(3333,p 0x2108162948)] [])
theorem t145537_ok : checkTreeNode 11 72 11 [6,2,10,1,0,9,5,0,3,4] [] [] t145537 = true := by
  decide +kernel
def t145536 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145536_ok : checkTreeNode 11 72 11 [6,2,0,1,0,9,5,0,3,4] [10] [] t145536 = true := by
  decide +kernel
def t145535 : CertTree := (.branch false t179362 [(2,t179363),(5,t179364),(7,t179365)])
theorem t145535_ok : checkTreeNode 11 72 11 [6,2,0,1,9,0,5,0,3,4] [] [] t145535 = true := by
  dsimp only [t145535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179362_ok,t179363_ok,t179364_ok,t179365_ok]
  decide +kernel
def t145534 : CertTree := (.branch false t179359 [(2,t179360),(4,t179361)])
theorem t145534_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,10,9,3,4] [] [] t145534 = true := by
  dsimp only [t145534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179359_ok,t179360_ok,t179361_ok]
  decide +kernel
def t145533 : CertTree := (.conflictDup 3 6 7 10)
theorem t145533_ok : checkTreeNode 11 72 11 [6,2,0,1,10,5,0,9,3,4] [] [] t145533 = true := by
  decide +kernel
def t145532 : CertTree := (.conflictDup 1 3 7 9)
theorem t145532_ok : checkTreeNode 11 72 11 [6,2,10,1,0,5,0,9,3,4] [] [] t145532 = true := by
  decide +kernel
def t145531 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145531_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,0,9,3,4] [10] [] t145531 = true := by
  decide +kernel
def t145530 : CertTree := (.branch false t179356 [(2,t179357),(4,t179358)])
theorem t145530_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,9,10,3,4] [] [] t145530 = true := by
  dsimp only [t145530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179356_ok,t179357_ok,t179358_ok]
  decide +kernel
def t145529 : CertTree := (.advance 3 5 t179355)
theorem t145529_ok : checkTreeNode 11 72 11 [6,2,0,1,10,5,9,0,3,4] [] [] t145529 = true := by
  dsimp only [t145529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179355_ok]
  decide +kernel
def t145528 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t145528_ok : checkTreeNode 11 72 11 [6,2,10,1,0,5,9,0,3,4] [] [] t145528 = true := by
  decide +kernel
def t145527 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145527_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,9,0,3,4] [10] [] t145527 = true := by
  decide +kernel
def t145526 : CertTree := (.branch false t179351 [(2,t179352),(6,t179353),(7,t179354)])
theorem t145526_ok : checkTreeNode 11 72 11 [6,2,0,1,9,5,0,0,3,4] [] [] t145526 = true := by
  dsimp only [t145526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179351_ok,t179352_ok,t179353_ok,t179354_ok]
  decide +kernel
def t106516 : CertTree := (.branch false t145662 [(2,t145663),(4,t145664),(6,t145665)])
theorem t106516_ok : checkTreeNode 11 72 10 [7,2,0,1,0,4,0,6,5,3] [] [] t106516 = true := by
  dsimp only [t106516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145662_ok,t145663_ok,t145664_ok,t145665_ok]
  decide +kernel
def t106515 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106515_ok : checkTreeNode 11 72 10 [6,2,0,1,0,4,9,5,7,3] [] [] t106515 = true := by
  decide +kernel
def t106514 : CertTree := (.conflictDup 3 5 8 10)
theorem t106514_ok : checkTreeNode 11 72 10 [6,2,0,1,9,4,0,5,7,3] [] [] t106514 = true := by
  decide +kernel
def t106513 : CertTree := (.conflictDup 2 4 8 10)
theorem t106513_ok : checkTreeNode 11 72 10 [6,2,9,1,0,4,0,5,7,3] [] [] t106513 = true := by
  decide +kernel
def t106512 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106512_ok : checkTreeNode 11 72 10 [6,2,0,1,0,4,0,5,7,3] [9] [] t106512 = true := by
  decide +kernel
def t106511 : CertTree := (.advance 8 10 t145661)
theorem t106511_ok : checkTreeNode 11 72 10 [6,2,0,1,0,4,5,0,7,3] [] [] t106511 = true := by
  dsimp only [t106511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145661_ok]
  decide +kernel
def t106510 : CertTree := (.branch false t145657 [(2,t145658),(4,t145659),(6,t145660)])
theorem t106510_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,0,8,6,3] [] [] t106510 = true := by
  dsimp only [t106510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145657_ok,t145658_ok,t145659_ok,t145660_ok]
  decide +kernel
def t106509 : CertTree := (.branch false t145653 [(2,t145654),(4,t145655),(7,t145656)])
theorem t106509_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,8,0,6,3] [] [] t106509 = true := by
  dsimp only [t106509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145653_ok,t145654_ok,t145655_ok,t145656_ok]
  decide +kernel
def t106508 : CertTree := (.branch false t145650 [(2,t145651),(4,t145652)])
theorem t106508_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,9,6,8,3] [] [] t106508 = true := by
  dsimp only [t106508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145650_ok,t145651_ok,t145652_ok]
  decide +kernel
def t106507 : CertTree := (.conflictDup 3 6 7 9)
theorem t106507_ok : checkTreeNode 11 72 10 [5,2,0,1,9,4,0,6,8,3] [] [] t106507 = true := by
  decide +kernel
def t106506 : CertTree := (.conflictDup 1 3 8 10)
theorem t106506_ok : checkTreeNode 11 72 10 [5,2,9,1,0,4,0,6,8,3] [] [] t106506 = true := by
  decide +kernel
def t106505 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106505_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,0,6,8,3] [9] [] t106505 = true := by
  decide +kernel
def t106504 : CertTree := (.conflictDup 5 7 8 10)
theorem t106504_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,8,6,9,3] [] [] t106504 = true := by
  decide +kernel
def t106503 : CertTree := (.conflictDup 3 6 6 8)
theorem t106503_ok : checkTreeNode 11 72 10 [5,2,0,1,9,4,8,6,0,3] [] [] t106503 = true := by
  decide +kernel
def t106502 : CertTree := (.conflictDup 1 4 5 7)
theorem t106502_ok : checkTreeNode 11 72 10 [5,2,9,1,0,4,8,6,0,3] [] [] t106502 = true := by
  decide +kernel
def t106501 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106501_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,8,6,0,3] [9] [] t106501 = true := by
  decide +kernel
def t106500 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106500_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,6,9,8,3] [] [] t106500 = true := by
  decide +kernel
def t106499 : CertTree := (.conflictDup 3 5 5 7)
theorem t106499_ok : checkTreeNode 11 72 10 [5,2,0,1,9,4,6,0,8,3] [] [] t106499 = true := by
  decide +kernel
def t106498 : CertTree := (.conflictDup 1 3 8 10)
theorem t106498_ok : checkTreeNode 11 72 10 [5,2,9,1,0,4,6,0,8,3] [] [] t106498 = true := by
  decide +kernel
def t106497 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106497_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,6,0,8,3] [9] [] t106497 = true := by
  decide +kernel
def t106496 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t106496_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,6,8,9,3] [] [] t106496 = true := by
  decide +kernel
def t106495 : CertTree := (.conflictDup 3 6 6 8)
theorem t106495_ok : checkTreeNode 11 72 10 [5,2,0,1,9,4,6,8,0,3] [] [] t106495 = true := by
  decide +kernel
def t106494 : CertTree := (.conflictDup 2 4 5 7)
theorem t106494_ok : checkTreeNode 11 72 10 [5,2,9,1,0,4,6,8,0,3] [] [] t106494 = true := by
  decide +kernel
def t106493 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106493_ok : checkTreeNode 11 72 10 [5,2,0,1,0,4,6,8,0,3] [9] [] t106493 = true := by
  decide +kernel
def t106382 : CertTree := (.branch false t145540 [(2,t145541),(4,t145542),(5,t145543)])
theorem t106382_ok : checkTreeNode 11 72 10 [6,2,0,1,0,0,5,9,3,4] [] [] t106382 = true := by
  dsimp only [t106382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145540_ok,t145541_ok,t145542_ok,t145543_ok]
  decide +kernel
def t106381 : CertTree := (.branch false t145536 [(2,t145537),(4,t145538),(7,t145539)])
theorem t106381_ok : checkTreeNode 11 72 10 [6,2,0,1,0,9,5,0,3,4] [] [] t106381 = true := by
  dsimp only [t106381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145536_ok,t145537_ok,t145538_ok,t145539_ok]
  decide +kernel
def t106380 : CertTree := (.advance 3 5 t145535)
theorem t106380_ok : checkTreeNode 11 72 10 [6,2,0,1,9,0,5,0,3,4] [] [] t106380 = true := by
  dsimp only [t106380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145535_ok]
  decide +kernel
def t106379 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a),(1667,p 0x318c)] [])
theorem t106379_ok : checkTreeNode 11 72 10 [6,2,9,1,0,0,5,0,3,4] [] [] t106379 = true := by
  decide +kernel
def t106378 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106378_ok : checkTreeNode 11 72 10 [6,2,0,1,0,0,5,0,3,4] [9] [] t106378 = true := by
  decide +kernel
def t106377 : CertTree := (.branch false t145531 [(2,t145532),(4,t145533),(6,t145534)])
theorem t106377_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,0,9,3,4] [] [] t106377 = true := by
  dsimp only [t106377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145531_ok,t145532_ok,t145533_ok,t145534_ok]
  decide +kernel
def t106376 : CertTree := (.branch false t145527 [(2,t145528),(4,t145529),(7,t145530)])
theorem t106376_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,9,0,3,4] [] [] t106376 = true := by
  dsimp only [t106376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145527_ok,t145528_ok,t145529_ok,t145530_ok]
  decide +kernel
def t106375 : CertTree := (.advance 3 5 t145526)
theorem t106375_ok : checkTreeNode 11 72 10 [6,2,0,1,9,5,0,0,3,4] [] [] t106375 = true := by
  dsimp only [t106375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145526_ok]
  decide +kernel
def t106374 : CertTree := (.dual 3 [(1,p 0xa9e39cc2c52902946)] [])
theorem t106374_ok : checkTreeNode 11 72 10 [6,2,9,1,0,5,0,0,3,4] [] [] t106374 = true := by
  decide +kernel
def t106373 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106373_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,0,0,3,4] [9] [] t106373 = true := by
  decide +kernel
def t67165 : CertTree := (.advance 0 2 t106516)
theorem t67165_ok : checkTreeNode 11 72 9 [7,2,0,1,0,4,0,6,5,3] [] [] t67165 = true := by
  dsimp only [t67165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106516_ok]
  decide +kernel
def t67164 : CertTree := (.branch false t106512 [(2,t106513),(4,t106514),(6,t106515)])
theorem t67164_ok : checkTreeNode 11 72 9 [6,2,0,1,0,4,0,5,7,3] [] [] t67164 = true := by
  dsimp only [t67164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106512_ok,t106513_ok,t106514_ok,t106515_ok]
  decide +kernel
def t67163 : CertTree := (.advance 5 7 t106511)
theorem t67163_ok : checkTreeNode 11 72 9 [6,2,0,1,0,4,5,0,7,3] [] [] t67163 = true := by
  dsimp only [t67163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106511_ok]
  decide +kernel
def t67162 : CertTree := (.advance 8 10 t106510)
theorem t67162_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,0,8,6,3] [] [] t67162 = true := by
  dsimp only [t67162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106510_ok]
  decide +kernel
def t67161 : CertTree := (.advance 8 10 t106509)
theorem t67161_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,8,0,6,3] [] [] t67161 = true := by
  dsimp only [t67161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106509_ok]
  decide +kernel
def t67160 : CertTree := (.conflictDup 3 5 8 10)
theorem t67160_ok : checkTreeNode 11 72 9 [5,2,0,1,8,4,0,0,6,3] [] [] t67160 = true := by
  decide +kernel
def t67159 : CertTree := (.conflictDup 2 4 8 10)
theorem t67159_ok : checkTreeNode 11 72 9 [5,2,8,1,0,4,0,0,6,3] [] [] t67159 = true := by
  decide +kernel
def t67158 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67158_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,0,0,6,3] [8] [] t67158 = true := by
  decide +kernel
def t67157 : CertTree := (.branch false t106505 [(2,t106506),(4,t106507),(6,t106508)])
theorem t67157_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,0,6,8,3] [] [] t67157 = true := by
  dsimp only [t67157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106505_ok,t106506_ok,t106507_ok,t106508_ok]
  decide +kernel
def t67156 : CertTree := (.branch false t106501 [(2,t106502),(4,t106503),(8,t106504)])
theorem t67156_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,8,6,0,3] [] [] t67156 = true := by
  dsimp only [t67156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106501_ok,t106502_ok,t106503_ok,t106504_ok]
  decide +kernel
def t67155 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67155_ok : checkTreeNode 11 72 9 [5,2,0,1,8,4,0,6,0,3] [] [] t67155 = true := by
  decide +kernel
def t67154 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67154_ok : checkTreeNode 11 72 9 [5,2,8,1,0,4,0,6,0,3] [] [] t67154 = true := by
  decide +kernel
def t67153 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67153_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,0,6,0,3] [8] [] t67153 = true := by
  decide +kernel
def t67152 : CertTree := (.branch false t106497 [(2,t106498),(4,t106499),(7,t106500)])
theorem t67152_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,6,0,8,3] [] [] t67152 = true := by
  dsimp only [t67152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106497_ok,t106498_ok,t106499_ok,t106500_ok]
  decide +kernel
def t67151 : CertTree := (.branch false t106493 [(2,t106494),(4,t106495),(8,t106496)])
theorem t67151_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,6,8,0,3] [] [] t67151 = true := by
  dsimp only [t67151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106493_ok,t106494_ok,t106495_ok,t106496_ok]
  decide +kernel
def t67150 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t67150_ok : checkTreeNode 11 72 9 [5,2,0,1,8,4,6,0,0,3] [] [] t67150 = true := by
  decide +kernel
def t67149 : CertTree := (.conflictDup 1 3 5 7)
theorem t67149_ok : checkTreeNode 11 72 9 [5,2,8,1,0,4,6,0,0,3] [] [] t67149 = true := by
  decide +kernel
def t67148 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67148_ok : checkTreeNode 11 72 9 [5,2,0,1,0,4,6,0,0,3] [8] [] t67148 = true := by
  decide +kernel
def t67096 : CertTree := (.branch false t106378 [(2,t106379),(4,t106380),(5,t106381),(7,t106382)])
theorem t67096_ok : checkTreeNode 11 72 9 [6,2,0,1,0,0,5,0,3,4] [] [] t67096 = true := by
  dsimp only [t67096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106378_ok,t106379_ok,t106380_ok,t106381_ok,t106382_ok]
  decide +kernel
def t67095 : CertTree := (.branch false t106373 [(2,t106374),(4,t106375),(6,t106376),(7,t106377)])
theorem t67095_ok : checkTreeNode 11 72 9 [6,2,0,1,0,5,0,0,3,4] [] [] t67095 = true := by
  dsimp only [t67095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106373_ok,t106374_ok,t106375_ok,t106376_ok,t106377_ok]
  decide +kernel
def t35636 : CertTree := (.conflictDup 5 7 7 9)
theorem t35636_ok : checkTreeNode 11 72 8 [0,2,0,1,0,4,7,6,5,3] [] [] t35636 = true := by
  decide +kernel
def t35635 : CertTree := (.conflictDup 3 5 8 10)
theorem t35635_ok : checkTreeNode 11 72 8 [0,2,0,1,7,4,0,6,5,3] [] [] t35635 = true := by
  decide +kernel
def t35634 : CertTree := (.conflictDup 2 4 8 10)
theorem t35634_ok : checkTreeNode 11 72 8 [0,2,7,1,0,4,0,6,5,3] [] [] t35634 = true := by
  decide +kernel
def t35633 : CertTree := (.advance 8 10 t67165)
theorem t35633_ok : checkTreeNode 11 72 8 [7,2,0,1,0,4,0,6,5,3] [] [] t35633 = true := by
  dsimp only [t35633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67165_ok]
  decide +kernel
def t35632 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t35632_ok : checkTreeNode 11 72 8 [0,2,0,1,0,4,0,6,5,3] [7] [] t35632 = true := by
  decide +kernel
def t35631 : CertTree := (.conflictDup 5 7 7 9)
theorem t35631_ok : checkTreeNode 11 72 8 [0,2,0,1,0,4,7,5,6,3] [] [] t35631 = true := by
  decide +kernel
def t35630 : CertTree := (.conflictDup 4 6 7 9)
theorem t35630_ok : checkTreeNode 11 72 8 [0,2,0,1,7,4,0,5,6,3] [] [] t35630 = true := by
  decide +kernel
def t35629 : CertTree := (.conflictDup 1 3 8 10)
theorem t35629_ok : checkTreeNode 11 72 8 [0,2,7,1,0,4,0,5,6,3] [] [] t35629 = true := by
  decide +kernel
def t35628 : CertTree := (.conflictDup 0 2 8 10)
theorem t35628_ok : checkTreeNode 11 72 8 [7,2,0,1,0,4,0,5,6,3] [] [] t35628 = true := by
  decide +kernel
def t35627 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t35627_ok : checkTreeNode 11 72 8 [0,2,0,1,0,4,0,5,6,3] [7] [] t35627 = true := by
  decide +kernel
def t35626 : CertTree := (.advance 0 2 t67164)
theorem t35626_ok : checkTreeNode 11 72 8 [6,2,0,1,0,4,0,5,7,3] [] [] t35626 = true := by
  dsimp only [t35626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67164_ok]
  decide +kernel
def t35625 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35625_ok : checkTreeNode 11 72 8 [6,2,0,1,0,4,7,5,0,3] [] [] t35625 = true := by
  decide +kernel
def t35624 : CertTree := (.conflictDup 0 2 3 5)
theorem t35624_ok : checkTreeNode 11 72 8 [6,2,0,1,7,4,0,5,0,3] [] [] t35624 = true := by
  decide +kernel
def t35623 : CertTree := (.conflictDup 0 2 2 4)
theorem t35623_ok : checkTreeNode 11 72 8 [6,2,7,1,0,4,0,5,0,3] [] [] t35623 = true := by
  decide +kernel
def t35622 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35622_ok : checkTreeNode 11 72 8 [6,2,0,1,0,4,0,5,0,3] [7] [] t35622 = true := by
  decide +kernel
def t35621 : CertTree := (.advance 0 2 t67163)
theorem t35621_ok : checkTreeNode 11 72 8 [6,2,0,1,0,4,5,0,7,3] [] [] t35621 = true := by
  dsimp only [t35621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67163_ok]
  decide +kernel
def t35620 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35620_ok : checkTreeNode 11 72 8 [6,2,0,1,0,4,5,7,0,3] [] [] t35620 = true := by
  decide +kernel
def t35619 : CertTree := (.conflictDup 0 2 3 5)
theorem t35619_ok : checkTreeNode 11 72 8 [6,2,0,1,7,4,5,0,0,3] [] [] t35619 = true := by
  decide +kernel
def t35618 : CertTree := (.conflictDup 1 3 5 7)
theorem t35618_ok : checkTreeNode 11 72 8 [6,2,7,1,0,4,5,0,0,3] [] [] t35618 = true := by
  decide +kernel
def t35617 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t35617_ok : checkTreeNode 11 72 8 [6,2,0,1,0,4,5,0,0,3] [7] [] t35617 = true := by
  decide +kernel
def t35616 : CertTree := (.branch false t67158 [(2,t67159),(4,t67160),(6,t67161),(7,t67162)])
theorem t35616_ok : checkTreeNode 11 72 8 [5,2,0,1,0,4,0,0,6,3] [] [] t35616 = true := by
  dsimp only [t35616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67158_ok,t67159_ok,t67160_ok,t67161_ok,t67162_ok]
  decide +kernel
def t35615 : CertTree := (.branch false t67153 [(2,t67154),(4,t67155),(6,t67156),(8,t67157)])
theorem t35615_ok : checkTreeNode 11 72 8 [5,2,0,1,0,4,0,6,0,3] [] [] t35615 = true := by
  dsimp only [t35615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67153_ok,t67154_ok,t67155_ok,t67156_ok,t67157_ok]
  decide +kernel
def t35614 : CertTree := (.branch false t67148 [(2,t67149),(4,t67150),(7,t67151),(8,t67152)])
theorem t35614_ok : checkTreeNode 11 72 8 [5,2,0,1,0,4,6,0,0,3] [] [] t35614 = true := by
  dsimp only [t35614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67148_ok,t67149_ok,t67150_ok,t67151_ok,t67152_ok]
  decide +kernel
def t35589 : CertTree := (.advance 0 2 t67096)
theorem t35589_ok : checkTreeNode 11 72 8 [6,2,0,1,0,0,5,0,3,4] [] [] t35589 = true := by
  dsimp only [t35589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67096_ok]
  decide +kernel
def t35588 : CertTree := (.advance 0 2 t67095)
theorem t35588_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,0,0,3,4] [] [] t35588 = true := by
  dsimp only [t35588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67095_ok]
  decide +kernel
def t16087 : CertTree := (.branch false t35632 [(0,t35633),(2,t35634),(4,t35635),(6,t35636)])
theorem t16087_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,0,6,5,3] [] [] t16087 = true := by
  dsimp only [t16087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35632_ok,t35633_ok,t35634_ok,t35635_ok,t35636_ok]
  decide +kernel
def t16086 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16086_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,6,0,5,3] [] [] t16086 = true := by
  decide +kernel
def t16085 : CertTree := (.dual 9998 [(833,p 0x55528e610728739068c310d),(834,p 0x88e7385),(833,p 0x108405),(833,p 0x5)] [])
theorem t16085_ok : checkTreeNode 11 72 7 [0,2,0,1,6,4,0,0,5,3] [] [] t16085 = true := by
  decide +kernel
def t16084 : CertTree := (.conflictDup 1 3 8 10)
theorem t16084_ok : checkTreeNode 11 72 7 [0,2,6,1,0,4,0,0,5,3] [] [] t16084 = true := by
  decide +kernel
def t16083 : CertTree := (.conflictDup 0 2 8 10)
theorem t16083_ok : checkTreeNode 11 72 7 [6,2,0,1,0,4,0,0,5,3] [] [] t16083 = true := by
  decide +kernel
def t16082 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16082_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,0,0,5,3] [6] [] t16082 = true := by
  decide +kernel
def t16081 : CertTree := (.branch false t35627 [(0,t35628),(2,t35629),(4,t35630),(6,t35631)])
theorem t16081_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,0,5,6,3] [] [] t16081 = true := by
  dsimp only [t16081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35627_ok,t35628_ok,t35629_ok,t35630_ok,t35631_ok]
  decide +kernel
def t16080 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t16080_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,6,5,0,3] [] [] t16080 = true := by
  decide +kernel
def t16079 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t16079_ok : checkTreeNode 11 72 7 [0,2,0,1,6,4,0,5,0,3] [] [] t16079 = true := by
  decide +kernel
def t16078 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16078_ok : checkTreeNode 11 72 7 [0,2,6,1,0,4,0,5,0,3] [] [] t16078 = true := by
  decide +kernel
def t16077 : CertTree := (.branch false t35622 [(2,t35623),(4,t35624),(6,t35625),(8,t35626)])
theorem t16077_ok : checkTreeNode 11 72 7 [6,2,0,1,0,4,0,5,0,3] [] [] t16077 = true := by
  dsimp only [t16077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35622_ok,t35623_ok,t35624_ok,t35625_ok,t35626_ok]
  decide +kernel
def t16076 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16076_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,0,5,0,3] [6] [] t16076 = true := by
  decide +kernel
def t16075 : CertTree := (.conflictDup 5 7 8 10)
theorem t16075_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,5,0,6,3] [] [] t16075 = true := by
  decide +kernel
def t16074 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t16074_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,5,6,0,3] [] [] t16074 = true := by
  decide +kernel
def t16073 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t16073_ok : checkTreeNode 11 72 7 [0,2,0,1,6,4,5,0,0,3] [] [] t16073 = true := by
  decide +kernel
def t16072 : CertTree := (.conflictDup 1 4 5 7)
theorem t16072_ok : checkTreeNode 11 72 7 [0,2,6,1,0,4,5,0,0,3] [] [] t16072 = true := by
  decide +kernel
def t16071 : CertTree := (.branch false t35617 [(2,t35618),(4,t35619),(7,t35620),(8,t35621)])
theorem t16071_ok : checkTreeNode 11 72 7 [6,2,0,1,0,4,5,0,0,3] [] [] t16071 = true := by
  dsimp only [t16071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35617_ok,t35618_ok,t35619_ok,t35620_ok,t35621_ok]
  decide +kernel
def t16070 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t16070_ok : checkTreeNode 11 72 7 [0,2,0,1,0,4,5,0,0,3] [6] [] t16070 = true := by
  decide +kernel
def t16069 : CertTree := (.advance 0 2 t35616)
theorem t16069_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,0,0,6,3] [] [] t16069 = true := by
  dsimp only [t16069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35616_ok]
  decide +kernel
def t16068 : CertTree := (.advance 0 2 t35615)
theorem t16068_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,0,6,0,3] [] [] t16068 = true := by
  dsimp only [t16068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35615_ok]
  decide +kernel
def t16067 : CertTree := (.advance 0 2 t35614)
theorem t16067_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,6,0,0,3] [] [] t16067 = true := by
  dsimp only [t16067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35614_ok]
  decide +kernel
def t16066 : CertTree := (.conflictDup 0 2 3 5)
theorem t16066_ok : checkTreeNode 11 72 7 [5,2,0,1,6,4,0,0,0,3] [] [] t16066 = true := by
  decide +kernel
def t16065 : CertTree := (.conflictDup 0 2 2 4)
theorem t16065_ok : checkTreeNode 11 72 7 [5,2,6,1,0,4,0,0,0,3] [] [] t16065 = true := by
  decide +kernel
def t16064 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16064_ok : checkTreeNode 11 72 7 [5,2,0,1,0,4,0,0,0,3] [6] [] t16064 = true := by
  decide +kernel
def t16059 : CertTree := (.dual 30 [(1,p 0x1544729068a310b),(2,p 0x113c62905883109),(2,p 0xf3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t16059_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,5,6,3,4] [] [] t16059 = true := by
  decide +kernel
def t16058 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t16058_ok : checkTreeNode 11 72 7 [0,2,0,1,0,6,5,0,3,4] [] [] t16058 = true := by
  decide +kernel
def t16057 : CertTree := (.conflictDup 3 5 8 10)
theorem t16057_ok : checkTreeNode 11 72 7 [0,2,0,1,6,0,5,0,3,4] [] [] t16057 = true := by
  decide +kernel
def t16056 : CertTree := (.conflictDup 2 4 8 10)
theorem t16056_ok : checkTreeNode 11 72 7 [0,2,6,1,0,0,5,0,3,4] [] [] t16056 = true := by
  decide +kernel
def t16055 : CertTree := (.advance 8 10 t35589)
theorem t16055_ok : checkTreeNode 11 72 7 [6,2,0,1,0,0,5,0,3,4] [] [] t16055 = true := by
  dsimp only [t16055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35589_ok]
  decide +kernel
def t16054 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t16054_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,5,0,3,4] [6] [] t16054 = true := by
  decide +kernel
def t16053 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105),(2,p 0x3)] [])
theorem t16053_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,6,3,4] [] [] t16053 = true := by
  decide +kernel
def t16052 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t16052_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,6,0,3,4] [] [] t16052 = true := by
  decide +kernel
def t16051 : CertTree := (.conflictDup 3 5 8 10)
theorem t16051_ok : checkTreeNode 11 72 7 [0,2,0,1,6,5,0,0,3,4] [] [] t16051 = true := by
  decide +kernel
def t16050 : CertTree := (.conflictDup 2 4 8 10)
theorem t16050_ok : checkTreeNode 11 72 7 [0,2,6,1,0,5,0,0,3,4] [] [] t16050 = true := by
  decide +kernel
def t16049 : CertTree := (.advance 8 10 t35588)
theorem t16049_ok : checkTreeNode 11 72 7 [6,2,0,1,0,5,0,0,3,4] [] [] t16049 = true := by
  dsimp only [t16049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35588_ok]
  decide +kernel
def t16048 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16048_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,0,3,4] [6] [] t16048 = true := by
  decide +kernel
def t5565 : CertTree := (.branch false t16082 [(0,t16083),(2,t16084),(4,t16085),(6,t16086),(7,t16087)])
theorem t5565_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,0,0,5,3] [] [] t5565 = true := by
  dsimp only [t5565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16082_ok,t16083_ok,t16084_ok,t16085_ok,t16086_ok,t16087_ok]
  decide +kernel
def t5564 : CertTree := (.branch false t16076 [(0,t16077),(2,t16078),(4,t16079),(6,t16080),(8,t16081)])
theorem t5564_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,0,5,0,3] [] [] t5564 = true := by
  dsimp only [t5564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16076_ok,t16077_ok,t16078_ok,t16079_ok,t16080_ok,t16081_ok]
  decide +kernel
def t5563 : CertTree := (.branch false t16070 [(0,t16071),(2,t16072),(4,t16073),(7,t16074),(8,t16075)])
theorem t5563_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,5,0,0,3] [] [] t5563 = true := by
  dsimp only [t5563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16070_ok,t16071_ok,t16072_ok,t16073_ok,t16074_ok,t16075_ok]
  decide +kernel
def t5562 : CertTree := (.dual 10002 [(370,p 0x1555524e610728839068c310d),(618,p 0x1555520e60e728739058a310b),(308,p 0x2a98e7385),(679,p 0x2a88e7385),(62,p 0xa908405),(617,p 0x9908405),(679,p 0x129485)] [])
theorem t5562_ok : checkTreeNode 11 72 6 [0,2,0,1,5,4,0,0,0,3] [] [] t5562 = true := by
  decide +kernel
def t5561 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5561_ok : checkTreeNode 11 72 6 [0,2,5,1,0,4,0,0,0,3] [] [] t5561 = true := by
  decide +kernel
def t5560 : CertTree := (.branch false t16064 [(2,t16065),(4,t16066),(6,t16067),(7,t16068),(8,t16069)])
theorem t5560_ok : checkTreeNode 11 72 6 [5,2,0,1,0,4,0,0,0,3] [] [] t5560 = true := by
  dsimp only [t5560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16064_ok,t16065_ok,t16066_ok,t16067_ok,t16068_ok,t16069_ok]
  decide +kernel
def t5559 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5559_ok : checkTreeNode 11 72 6 [0,2,0,1,0,4,0,0,0,3] [5] [] t5559 = true := by
  decide +kernel
def t5551 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t5551_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,5,3,4] [] [] t5551 = true := by
  decide +kernel
def t5550 : CertTree := (.branch false t16054 [(0,t16055),(2,t16056),(4,t16057),(5,t16058),(7,t16059)])
theorem t5550_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,5,0,3,4] [] [] t5550 = true := by
  dsimp only [t5550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16054_ok,t16055_ok,t16056_ok,t16057_ok,t16058_ok,t16059_ok]
  decide +kernel
def t5549 : CertTree := (.branch false t16048 [(0,t16049),(2,t16050),(4,t16051),(6,t16052),(7,t16053)])
theorem t5549_ok : checkTreeNode 11 72 6 [0,2,0,1,0,5,0,0,3,4] [] [] t5549 = true := by
  dsimp only [t5549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16048_ok,t16049_ok,t16050_ok,t16051_ok,t16052_ok,t16053_ok]
  decide +kernel
def t5548 : CertTree := (.dual 10002 [(526,p 0xaaa890628731068c310b),(527,p 0xaaa78e628731058a3109),(1579,p 0x2278c6305),(1052,p 0x108405)] [])
theorem t5548_ok : checkTreeNode 11 72 6 [0,2,0,1,5,0,0,0,3,4] [] [] t5548 = true := by
  decide +kernel
def t5547 : CertTree := (.conflictDup 1 3 8 10)
theorem t5547_ok : checkTreeNode 11 72 6 [0,2,5,1,0,0,0,0,3,4] [] [] t5547 = true := by
  decide +kernel
def t5546 : CertTree := (.conflictDup 0 2 8 10)
theorem t5546_ok : checkTreeNode 11 72 6 [5,2,0,1,0,0,0,0,3,4] [] [] t5546 = true := by
  decide +kernel
def t5545 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t5545_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,0,3,4] [5] [] t5545 = true := by
  decide +kernel
def t1502 : CertTree := (.branch false t5559 [(0,t5560),(2,t5561),(4,t5562),(6,t5563),(7,t5564),(8,t5565)])
theorem t1502_ok : checkTreeNode 11 72 5 [0,2,0,1,0,4,0,0,0,3] [] [] t1502 = true := by
  dsimp only [t1502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5559_ok,t5560_ok,t5561_ok,t5562_ok,t5563_ok,t5564_ok,t5565_ok]
  decide +kernel
def t1501 : CertTree := (.dual 20 [(1,p 0x2aaaa890628831068c310b),(1,p 0x2aaaa88e628731058a310b),(2,p 0xaa278c6305),(2,p 0xa908405),(2,p 0x3)] [])
theorem t1501_ok : checkTreeNode 11 72 5 [0,2,0,1,4,0,0,0,0,3] [] [] t1501 = true := by
  decide +kernel
def t1500 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a30a510b),(2,p 0x1555544f18a40a5189),(2,p 0xaaa79e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t1500_ok : checkTreeNode 11 72 5 [0,2,4,1,0,0,0,0,0,3] [] [] t1500 = true := by
  decide +kernel
def t1498 : CertTree := (.dual 30 [(1,p 0x55555544729068a310b),(2,p 0x5555513c62905883109),(2,p 0x5553cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t1498_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,0,0,3] [4] [] t1498 = true := by
  decide +kernel
def t1497 : CertTree := (.branch false t5545 [(0,t5546),(2,t5547),(4,t5548),(5,t5549),(6,t5550),(7,t5551)])
theorem t1497_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,0,3,4] [] [] t1497 = true := by
  dsimp only [t1497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5545_ok,t5546_ok,t5547_ok,t5548_ok,t5549_ok,t5550_ok,t5551_ok]
  decide +kernel
end Pure11L72
