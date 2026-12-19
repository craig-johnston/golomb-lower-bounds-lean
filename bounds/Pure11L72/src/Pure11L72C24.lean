import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218723 : CertTree := (.conflictDup 0 3 7 9)
theorem t218723_ok : checkTreeNode 11 72 14 [5,3,11,1,0,2,7,13,6,4] [] [] t218723 = true := by
  decide +kernel
def t218722 : CertTree := (.conflictDup 1 4 4 6)
theorem t218722_ok : checkTreeNode 11 72 14 [5,3,11,1,13,2,7,0,6,4] [] [] t218722 = true := by
  decide +kernel
def t218721 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218721_ok : checkTreeNode 11 72 14 [5,3,11,1,0,2,7,0,6,4] [13] [] t218721 = true := by
  decide +kernel
def t204745 : CertTree := (.branch false t218721 [(4,t218722),(7,t218723)])
theorem t204745_ok : checkTreeNode 11 72 13 [5,3,11,1,0,2,7,0,6,4] [] [] t204745 = true := by
  dsimp only [t204745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218721_ok,t218722_ok,t218723_ok]
  decide +kernel
def t179529 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t179529_ok : checkTreeNode 11 72 12 [5,3,0,1,0,2,7,11,6,4] [] [] t179529 = true := by
  decide +kernel
def t179528 : CertTree := (.dual 10005 [(667,p 0x1529071483094144a083c718838c2),(1333,p 0x4210)] [])
theorem t179528_ok : checkTreeNode 11 72 12 [5,3,0,1,11,2,7,0,6,4] [] [] t179528 = true := by
  decide +kernel
def t179527 : CertTree := (.advance 2 4 t204745)
theorem t179527_ok : checkTreeNode 11 72 12 [5,3,11,1,0,2,7,0,6,4] [] [] t179527 = true := by
  dsimp only [t179527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204745_ok]
  decide +kernel
def t179526 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t179526_ok : checkTreeNode 11 72 12 [5,3,0,1,0,2,7,0,6,4] [11] [] t179526 = true := by
  decide +kernel
def t145714 : CertTree := (.branch false t179526 [(2,t179527),(4,t179528),(7,t179529)])
theorem t145714_ok : checkTreeNode 11 72 11 [5,3,0,1,0,2,7,0,6,4] [] [] t145714 = true := by
  dsimp only [t145714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179526_ok,t179527_ok,t179528_ok,t179529_ok]
  decide +kernel
def t106634 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106634_ok : checkTreeNode 11 72 10 [5,3,0,1,0,2,9,7,6,4] [] [] t106634 = true := by
  decide +kernel
def t106633 : CertTree := (.conflictDup 3 5 8 10)
theorem t106633_ok : checkTreeNode 11 72 10 [5,3,0,1,9,2,0,7,6,4] [] [] t106633 = true := by
  decide +kernel
def t106632 : CertTree := (.conflictDup 2 4 8 10)
theorem t106632_ok : checkTreeNode 11 72 10 [5,3,9,1,0,2,0,7,6,4] [] [] t106632 = true := by
  decide +kernel
def t106631 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106631_ok : checkTreeNode 11 72 10 [5,3,0,1,0,2,0,7,6,4] [9] [] t106631 = true := by
  decide +kernel
def t106630 : CertTree := (.advance 8 10 t145714)
theorem t106630_ok : checkTreeNode 11 72 10 [5,3,0,1,0,2,7,0,6,4] [] [] t106630 = true := by
  dsimp only [t106630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145714_ok]
  decide +kernel
def t106629 : CertTree := (.conflictDup 5 7 8 10)
theorem t106629_ok : checkTreeNode 11 72 10 [5,3,0,1,0,2,9,6,7,4] [] [] t106629 = true := by
  decide +kernel
def t106628 : CertTree := (.conflictDup 4 6 8 10)
theorem t106628_ok : checkTreeNode 11 72 10 [5,3,0,1,9,2,0,6,7,4] [] [] t106628 = true := by
  decide +kernel
def t106627 : CertTree := (.conflictDup 0 3 7 10)
theorem t106627_ok : checkTreeNode 11 72 10 [5,3,9,1,0,2,0,6,7,4] [] [] t106627 = true := by
  decide +kernel
def t106626 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106626_ok : checkTreeNode 11 72 10 [5,3,0,1,0,2,0,6,7,4] [9] [] t106626 = true := by
  decide +kernel
def t106625 : CertTree := (.conflictDup 5 7 7 9)
theorem t106625_ok : checkTreeNode 11 72 10 [5,3,0,1,0,2,9,7,4,6] [] [] t106625 = true := by
  decide +kernel
def t106624 : CertTree := (.conflictDup 3 5 8 10)
theorem t106624_ok : checkTreeNode 11 72 10 [5,3,0,1,9,2,0,7,4,6] [] [] t106624 = true := by
  decide +kernel
def t106623 : CertTree := (.conflictDup 2 4 8 10)
theorem t106623_ok : checkTreeNode 11 72 10 [5,3,9,1,0,2,0,7,4,6] [] [] t106623 = true := by
  decide +kernel
def t106622 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106622_ok : checkTreeNode 11 72 10 [5,3,0,1,0,2,0,7,4,6] [9] [] t106622 = true := by
  decide +kernel
def t106621 : CertTree := (.conflictDup 5 7 8 10)
theorem t106621_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,9,8,6,5] [] [] t106621 = true := by
  decide +kernel
def t106620 : CertTree := (.conflictDup 4 6 8 10)
theorem t106620_ok : checkTreeNode 11 72 10 [4,3,0,1,9,2,0,8,6,5] [] [] t106620 = true := by
  decide +kernel
def t106619 : CertTree := (.dual 10000 [(2222,p 0x1e39cc3452902946),(1111,p 0x3c7398294a),(3334,p 0x39ce)] [])
theorem t106619_ok : checkTreeNode 11 72 10 [4,3,9,1,0,2,0,8,6,5] [] [] t106619 = true := by
  decide +kernel
def t106618 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106618_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,0,8,6,5] [9] [] t106618 = true := by
  decide +kernel
def t106617 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t106617_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,8,9,6,5] [] [] t106617 = true := by
  decide +kernel
def t106616 : CertTree := (.conflictDup 4 6 8 10)
theorem t106616_ok : checkTreeNode 11 72 10 [4,3,0,1,9,2,8,0,6,5] [] [] t106616 = true := by
  decide +kernel
def t106615 : CertTree := (.conflictDup 2 4 5 7)
theorem t106615_ok : checkTreeNode 11 72 10 [4,3,9,1,0,2,8,0,6,5] [] [] t106615 = true := by
  decide +kernel
def t106614 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106614_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,8,0,6,5] [9] [] t106614 = true := by
  decide +kernel
def t106613 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106613_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,9,6,8,5] [] [] t106613 = true := by
  decide +kernel
def t106612 : CertTree := (.dual 12 [(1,p 0xa94730839441c834618830c2)] [])
theorem t106612_ok : checkTreeNode 11 72 10 [4,3,0,1,9,2,0,6,8,5] [] [] t106612 = true := by
  decide +kernel
def t106611 : CertTree := (.conflictDup 1 4 8 10)
theorem t106611_ok : checkTreeNode 11 72 10 [4,3,9,1,0,2,0,6,8,5] [] [] t106611 = true := by
  decide +kernel
def t106610 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106610_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,0,6,8,5] [9] [] t106610 = true := by
  decide +kernel
def t106609 : CertTree := (.conflictDup 5 7 8 10)
theorem t106609_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,9,8,5,6] [] [] t106609 = true := by
  decide +kernel
def t106608 : CertTree := (.conflictDup 4 6 8 10)
theorem t106608_ok : checkTreeNode 11 72 10 [4,3,0,1,9,2,0,8,5,6] [] [] t106608 = true := by
  decide +kernel
def t106607 : CertTree := (.conflictDup 1 4 7 9)
theorem t106607_ok : checkTreeNode 11 72 10 [4,3,9,1,0,2,0,8,5,6] [] [] t106607 = true := by
  decide +kernel
def t106606 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106606_ok : checkTreeNode 11 72 10 [4,3,0,1,0,2,0,8,5,6] [9] [] t106606 = true := by
  decide +kernel
def t67282 : CertTree := (.dual 10002 [(476,p 0x1e394834518820c2),(953,p 0x1e394824418820c2)] [])
theorem t67282_ok : checkTreeNode 11 72 9 [6,3,0,1,0,2,8,5,7,4] [] [] t67282 = true := by
  decide +kernel
def t67281 : CertTree := (.conflictDup 3 6 8 10)
theorem t67281_ok : checkTreeNode 11 72 9 [6,3,0,1,8,2,0,5,7,4] [] [] t67281 = true := by
  decide +kernel
def t67280 : CertTree := (.conflictDup 1 3 8 10)
theorem t67280_ok : checkTreeNode 11 72 9 [6,3,8,1,0,2,0,5,7,4] [] [] t67280 = true := by
  decide +kernel
def t67279 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67279_ok : checkTreeNode 11 72 9 [6,3,0,1,0,2,0,5,7,4] [8] [] t67279 = true := by
  decide +kernel
def t67278 : CertTree := (.branch false t106631 [(2,t106632),(4,t106633),(6,t106634)])
theorem t67278_ok : checkTreeNode 11 72 9 [5,3,0,1,0,2,0,7,6,4] [] [] t67278 = true := by
  dsimp only [t67278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106631_ok,t106632_ok,t106633_ok,t106634_ok]
  decide +kernel
def t67277 : CertTree := (.advance 5 7 t106630)
theorem t67277_ok : checkTreeNode 11 72 9 [5,3,0,1,0,2,7,0,6,4] [] [] t67277 = true := by
  dsimp only [t67277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106630_ok]
  decide +kernel
def t67276 : CertTree := (.branch false t106626 [(2,t106627),(4,t106628),(6,t106629)])
theorem t67276_ok : checkTreeNode 11 72 9 [5,3,0,1,0,2,0,6,7,4] [] [] t67276 = true := by
  dsimp only [t67276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106626_ok,t106627_ok,t106628_ok,t106629_ok]
  decide +kernel
def t67275 : CertTree := (.branch false t106622 [(2,t106623),(4,t106624),(6,t106625)])
theorem t67275_ok : checkTreeNode 11 72 9 [5,3,0,1,0,2,0,7,4,6] [] [] t67275 = true := by
  dsimp only [t67275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106622_ok,t106623_ok,t106624_ok,t106625_ok]
  decide +kernel
def t67274 : CertTree := (.branch false t106618 [(2,t106619),(4,t106620),(6,t106621)])
theorem t67274_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,0,8,6,5] [] [] t67274 = true := by
  dsimp only [t67274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106618_ok,t106619_ok,t106620_ok,t106621_ok]
  decide +kernel
def t67273 : CertTree := (.branch false t106614 [(2,t106615),(4,t106616),(7,t106617)])
theorem t67273_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,8,0,6,5] [] [] t67273 = true := by
  dsimp only [t67273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106614_ok,t106615_ok,t106616_ok,t106617_ok]
  decide +kernel
def t67272 : CertTree := (.conflictDup 3 6 8 10)
theorem t67272_ok : checkTreeNode 11 72 9 [4,3,0,1,8,2,0,0,6,5] [] [] t67272 = true := by
  decide +kernel
def t67271 : CertTree := (.conflictDup 1 3 8 10)
theorem t67271_ok : checkTreeNode 11 72 9 [4,3,8,1,0,2,0,0,6,5] [] [] t67271 = true := by
  decide +kernel
def t67270 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67270_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,0,0,6,5] [8] [] t67270 = true := by
  decide +kernel
def t67269 : CertTree := (.branch false t106610 [(2,t106611),(4,t106612),(6,t106613)])
theorem t67269_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,0,6,8,5] [] [] t67269 = true := by
  dsimp only [t67269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106610_ok,t106611_ok,t106612_ok,t106613_ok]
  decide +kernel
def t67268 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67268_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,8,6,0,5] [] [] t67268 = true := by
  decide +kernel
def t67267 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67267_ok : checkTreeNode 11 72 9 [4,3,0,1,8,2,0,6,0,5] [] [] t67267 = true := by
  decide +kernel
def t67266 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67266_ok : checkTreeNode 11 72 9 [4,3,8,1,0,2,0,6,0,5] [] [] t67266 = true := by
  decide +kernel
def t67265 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67265_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,0,6,0,5] [8] [] t67265 = true := by
  decide +kernel
def t67264 : CertTree := (.branch false t106606 [(2,t106607),(4,t106608),(6,t106609)])
theorem t67264_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,0,8,5,6] [] [] t67264 = true := by
  dsimp only [t67264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106606_ok,t106607_ok,t106608_ok,t106609_ok]
  decide +kernel
def t67263 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t67263_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,8,0,5,6] [] [] t67263 = true := by
  decide +kernel
def t67262 : CertTree := (.conflictDup 3 6 8 10)
theorem t67262_ok : checkTreeNode 11 72 9 [4,3,0,1,8,2,0,0,5,6] [] [] t67262 = true := by
  decide +kernel
def t67261 : CertTree := (.conflictDup 1 3 8 10)
theorem t67261_ok : checkTreeNode 11 72 9 [4,3,8,1,0,2,0,0,5,6] [] [] t67261 = true := by
  decide +kernel
def t67260 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67260_ok : checkTreeNode 11 72 9 [4,3,0,1,0,2,0,0,5,6] [8] [] t67260 = true := by
  decide +kernel
def t35765 : CertTree := (.branch false t67279 [(2,t67280),(4,t67281),(6,t67282)])
theorem t35765_ok : checkTreeNode 11 72 8 [6,3,0,1,0,2,0,5,7,4] [] [] t35765 = true := by
  dsimp only [t35765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67279_ok,t67280_ok,t67281_ok,t67282_ok]
  decide +kernel
def t35764 : CertTree := (.conflictDup 0 2 5 7)
theorem t35764_ok : checkTreeNode 11 72 8 [6,3,0,1,0,2,7,5,0,4] [] [] t35764 = true := by
  decide +kernel
def t35763 : CertTree := (.conflictDup 0 2 4 6)
theorem t35763_ok : checkTreeNode 11 72 8 [6,3,0,1,7,2,0,5,0,4] [] [] t35763 = true := by
  decide +kernel
def t35762 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t35762_ok : checkTreeNode 11 72 8 [6,3,7,1,0,2,0,5,0,4] [] [] t35762 = true := by
  decide +kernel
def t35761 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35761_ok : checkTreeNode 11 72 8 [6,3,0,1,0,2,0,5,0,4] [7] [] t35761 = true := by
  decide +kernel
def t35760 : CertTree := (.advance 0 2 t67278)
theorem t35760_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,0,7,6,4] [] [] t35760 = true := by
  dsimp only [t35760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67278_ok]
  decide +kernel
def t35759 : CertTree := (.advance 0 2 t67277)
theorem t35759_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,7,0,6,4] [] [] t35759 = true := by
  dsimp only [t35759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67277_ok]
  decide +kernel
def t35758 : CertTree := (.conflictDup 3 6 8 10)
theorem t35758_ok : checkTreeNode 11 72 8 [5,3,0,1,7,2,0,0,6,4] [] [] t35758 = true := by
  decide +kernel
def t35757 : CertTree := (.conflictDup 1 3 8 10)
theorem t35757_ok : checkTreeNode 11 72 8 [5,3,7,1,0,2,0,0,6,4] [] [] t35757 = true := by
  decide +kernel
def t35756 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35756_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,0,0,6,4] [7] [] t35756 = true := by
  decide +kernel
def t35755 : CertTree := (.advance 0 2 t67276)
theorem t35755_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,0,6,7,4] [] [] t35755 = true := by
  dsimp only [t35755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67276_ok]
  decide +kernel
def t35754 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35754_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,7,6,0,4] [] [] t35754 = true := by
  decide +kernel
def t35753 : CertTree := (.conflictDup 0 2 3 5)
theorem t35753_ok : checkTreeNode 11 72 8 [5,3,0,1,7,2,0,6,0,4] [] [] t35753 = true := by
  decide +kernel
def t35752 : CertTree := (.conflictDup 0 2 2 4)
theorem t35752_ok : checkTreeNode 11 72 8 [5,3,7,1,0,2,0,6,0,4] [] [] t35752 = true := by
  decide +kernel
def t35751 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35751_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,0,6,0,4] [7] [] t35751 = true := by
  decide +kernel
def t35750 : CertTree := (.advance 0 2 t67275)
theorem t35750_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,0,7,4,6] [] [] t35750 = true := by
  dsimp only [t35750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67275_ok]
  decide +kernel
def t35749 : CertTree := (.dual 10001 [(417,p 0x2a520e25061e394834518828c2),(833,p 0x2a520e25061e39482c418820c2)] [])
theorem t35749_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,7,0,4,6] [] [] t35749 = true := by
  decide +kernel
def t35748 : CertTree := (.conflictDup 3 6 8 10)
theorem t35748_ok : checkTreeNode 11 72 8 [5,3,0,1,7,2,0,0,4,6] [] [] t35748 = true := by
  decide +kernel
def t35747 : CertTree := (.conflictDup 1 3 8 10)
theorem t35747_ok : checkTreeNode 11 72 8 [5,3,7,1,0,2,0,0,4,6] [] [] t35747 = true := by
  decide +kernel
def t35746 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35746_ok : checkTreeNode 11 72 8 [5,3,0,1,0,2,0,0,4,6] [7] [] t35746 = true := by
  decide +kernel
def t35745 : CertTree := (.branch false t67270 [(2,t67271),(4,t67272),(6,t67273),(7,t67274)])
theorem t35745_ok : checkTreeNode 11 72 8 [4,3,0,1,0,2,0,0,6,5] [] [] t35745 = true := by
  dsimp only [t35745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67270_ok,t67271_ok,t67272_ok,t67273_ok,t67274_ok]
  decide +kernel
def t35744 : CertTree := (.branch false t67265 [(2,t67266),(4,t67267),(6,t67268),(8,t67269)])
theorem t35744_ok : checkTreeNode 11 72 8 [4,3,0,1,0,2,0,6,0,5] [] [] t35744 = true := by
  dsimp only [t35744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67265_ok,t67266_ok,t67267_ok,t67268_ok,t67269_ok]
  decide +kernel
def t35743 : CertTree := (.branch false t67260 [(2,t67261),(4,t67262),(6,t67263),(7,t67264)])
theorem t35743_ok : checkTreeNode 11 72 8 [4,3,0,1,0,2,0,0,5,6] [] [] t35743 = true := by
  dsimp only [t35743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67260_ok,t67261_ok,t67262_ok,t67263_ok,t67264_ok]
  decide +kernel
def t16261 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16261_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,0,6,5,4] [] [] t16261 = true := by
  decide +kernel
def t16260 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16260_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,6,0,5,4] [] [] t16260 = true := by
  decide +kernel
def t16259 : CertTree := (.conflictDup 3 6 8 10)
theorem t16259_ok : checkTreeNode 11 72 7 [0,3,0,1,6,2,0,0,5,4] [] [] t16259 = true := by
  decide +kernel
def t16258 : CertTree := (.conflictDup 1 3 8 10)
theorem t16258_ok : checkTreeNode 11 72 7 [0,3,6,1,0,2,0,0,5,4] [] [] t16258 = true := by
  decide +kernel
def t16257 : CertTree := (.conflictDup 0 2 8 10)
theorem t16257_ok : checkTreeNode 11 72 7 [6,3,0,1,0,2,0,0,5,4] [] [] t16257 = true := by
  decide +kernel
def t16256 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16256_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,0,0,5,4] [6] [] t16256 = true := by
  decide +kernel
def t16255 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16255_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,0,5,6,4] [] [] t16255 = true := by
  decide +kernel
def t16254 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c44729068a310b),(1053,p 0x54a4a0524e3c62905883109),(789,p 0x29290a5285),(2895,p 0x3)] [])
theorem t16254_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,6,5,0,4] [] [] t16254 = true := by
  decide +kernel
def t16253 : CertTree := (.dual 30 [(1,p 0xa94941528e610728739068a310b),(2,p 0x54a4a0a9073073945883109),(2,p 0x2a52503c73983863107),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t16253_ok : checkTreeNode 11 72 7 [0,3,0,1,6,2,0,5,0,4] [] [] t16253 = true := by
  decide +kernel
def t16252 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16252_ok : checkTreeNode 11 72 7 [0,3,6,1,0,2,0,5,0,4] [] [] t16252 = true := by
  decide +kernel
def t16251 : CertTree := (.branch false t35761 [(2,t35762),(4,t35763),(6,t35764),(8,t35765)])
theorem t16251_ok : checkTreeNode 11 72 7 [6,3,0,1,0,2,0,5,0,4] [] [] t16251 = true := by
  dsimp only [t16251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35761_ok,t35762_ok,t35763_ok,t35764_ok,t35765_ok]
  decide +kernel
def t16250 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16250_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,0,5,0,4] [6] [] t16250 = true := by
  decide +kernel
def t16249 : CertTree := (.branch false t35756 [(2,t35757),(4,t35758),(6,t35759),(7,t35760)])
theorem t16249_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,0,0,6,4] [] [] t16249 = true := by
  dsimp only [t16249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35756_ok,t35757_ok,t35758_ok,t35759_ok,t35760_ok]
  decide +kernel
def t16248 : CertTree := (.branch false t35751 [(2,t35752),(4,t35753),(6,t35754),(8,t35755)])
theorem t16248_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,0,6,0,4] [] [] t16248 = true := by
  dsimp only [t16248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35751_ok,t35752_ok,t35753_ok,t35754_ok,t35755_ok]
  decide +kernel
def t16247 : CertTree := (.conflictDup 0 2 5 7)
theorem t16247_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,6,0,0,4] [] [] t16247 = true := by
  decide +kernel
def t16246 : CertTree := (.conflictDup 0 2 4 6)
theorem t16246_ok : checkTreeNode 11 72 7 [5,3,0,1,6,2,0,0,0,4] [] [] t16246 = true := by
  decide +kernel
def t16245 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t16245_ok : checkTreeNode 11 72 7 [5,3,6,1,0,2,0,0,0,4] [] [] t16245 = true := by
  decide +kernel
def t16244 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16244_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,0,0,0,4] [6] [] t16244 = true := by
  decide +kernel
def t16243 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16243_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,0,6,4,5] [] [] t16243 = true := by
  decide +kernel
def t16242 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16242_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,6,0,4,5] [] [] t16242 = true := by
  decide +kernel
def t16241 : CertTree := (.conflictDup 3 6 8 10)
theorem t16241_ok : checkTreeNode 11 72 7 [0,3,0,1,6,2,0,0,4,5] [] [] t16241 = true := by
  decide +kernel
def t16240 : CertTree := (.conflictDup 1 3 8 10)
theorem t16240_ok : checkTreeNode 11 72 7 [0,3,6,1,0,2,0,0,4,5] [] [] t16240 = true := by
  decide +kernel
def t16239 : CertTree := (.conflictDup 0 2 8 10)
theorem t16239_ok : checkTreeNode 11 72 7 [6,3,0,1,0,2,0,0,4,5] [] [] t16239 = true := by
  decide +kernel
def t16238 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16238_ok : checkTreeNode 11 72 7 [0,3,0,1,0,2,0,0,4,5] [6] [] t16238 = true := by
  decide +kernel
def t16237 : CertTree := (.branch false t35746 [(2,t35747),(4,t35748),(6,t35749),(7,t35750)])
theorem t16237_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,0,0,4,6] [] [] t16237 = true := by
  dsimp only [t16237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35746_ok,t35747_ok,t35748_ok,t35749_ok,t35750_ok]
  decide +kernel
def t16236 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16236_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,0,6,4,0] [] [] t16236 = true := by
  decide +kernel
def t16235 : CertTree := (.conflictDup 0 2 5 7)
theorem t16235_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,6,0,4,0] [] [] t16235 = true := by
  decide +kernel
def t16234 : CertTree := (.conflictDup 0 2 4 6)
theorem t16234_ok : checkTreeNode 11 72 7 [5,3,0,1,6,2,0,0,4,0] [] [] t16234 = true := by
  decide +kernel
def t16233 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16233_ok : checkTreeNode 11 72 7 [5,3,6,1,0,2,0,0,4,0] [] [] t16233 = true := by
  decide +kernel
def t16232 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16232_ok : checkTreeNode 11 72 7 [5,3,0,1,0,2,0,0,4,0] [6] [] t16232 = true := by
  decide +kernel
def t16231 : CertTree := (.advance 0 2 t35745)
theorem t16231_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,0,0,6,5] [] [] t16231 = true := by
  dsimp only [t16231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35745_ok]
  decide +kernel
def t16230 : CertTree := (.advance 0 2 t35744)
theorem t16230_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,0,6,0,5] [] [] t16230 = true := by
  dsimp only [t16230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35744_ok]
  decide +kernel
def t16229 : CertTree := (.dual 20 [(1,p 0xaaa520e25061e39482c418820c2),(1,p 0xaaa4a0e21061e39482c418820c2),(1,p 0xaaa4a0e21061e394824418820c2),(3,p 0x4a52)] [])
theorem t16229_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,6,0,0,5] [] [] t16229 = true := by
  decide +kernel
def t16228 : CertTree := (.conflictDup 0 2 3 5)
theorem t16228_ok : checkTreeNode 11 72 7 [4,3,0,1,6,2,0,0,0,5] [] [] t16228 = true := by
  decide +kernel
def t16227 : CertTree := (.conflictDup 0 2 2 4)
theorem t16227_ok : checkTreeNode 11 72 7 [4,3,6,1,0,2,0,0,0,5] [] [] t16227 = true := by
  decide +kernel
def t16226 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16226_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,0,0,0,5] [6] [] t16226 = true := by
  decide +kernel
def t16225 : CertTree := (.advance 0 2 t35743)
theorem t16225_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,0,0,5,6] [] [] t16225 = true := by
  dsimp only [t16225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35743_ok]
  decide +kernel
def t16224 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16224_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,0,6,5,0] [] [] t16224 = true := by
  decide +kernel
def t16223 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16223_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,6,0,5,0] [] [] t16223 = true := by
  decide +kernel
def t16222 : CertTree := (.conflictDup 0 2 3 5)
theorem t16222_ok : checkTreeNode 11 72 7 [4,3,0,1,6,2,0,0,5,0] [] [] t16222 = true := by
  decide +kernel
def t16221 : CertTree := (.conflictDup 0 2 2 4)
theorem t16221_ok : checkTreeNode 11 72 7 [4,3,6,1,0,2,0,0,5,0] [] [] t16221 = true := by
  decide +kernel
def t16220 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16220_ok : checkTreeNode 11 72 7 [4,3,0,1,0,2,0,0,5,0] [6] [] t16220 = true := by
  decide +kernel
def t5635 : CertTree := (.branch false t16256 [(0,t16257),(2,t16258),(4,t16259),(6,t16260),(7,t16261)])
theorem t5635_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,0,0,5,4] [] [] t5635 = true := by
  dsimp only [t5635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16256_ok,t16257_ok,t16258_ok,t16259_ok,t16260_ok,t16261_ok]
  decide +kernel
def t5634 : CertTree := (.branch false t16250 [(0,t16251),(2,t16252),(4,t16253),(6,t16254),(8,t16255)])
theorem t5634_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,0,5,0,4] [] [] t5634 = true := by
  dsimp only [t5634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16250_ok,t16251_ok,t16252_ok,t16253_ok,t16254_ok,t16255_ok]
  decide +kernel
def t5633 : CertTree := (.dual 8 [(1,p 0x1554a41c4a0c3c729058a3109),(1,p 0x129485)] [])
theorem t5633_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,5,0,0,4] [] [] t5633 = true := by
  decide +kernel
def t5632 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t5632_ok : checkTreeNode 11 72 6 [0,3,0,1,5,2,0,0,0,4] [] [] t5632 = true := by
  decide +kernel
def t5631 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5631_ok : checkTreeNode 11 72 6 [0,3,5,1,0,2,0,0,0,4] [] [] t5631 = true := by
  decide +kernel
def t5630 : CertTree := (.branch false t16244 [(2,t16245),(4,t16246),(6,t16247),(7,t16248),(8,t16249)])
theorem t5630_ok : checkTreeNode 11 72 6 [5,3,0,1,0,2,0,0,0,4] [] [] t5630 = true := by
  dsimp only [t5630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16244_ok,t16245_ok,t16246_ok,t16247_ok,t16248_ok,t16249_ok]
  decide +kernel
def t5629 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5629_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,0,0,0,4] [5] [] t5629 = true := by
  decide +kernel
def t5628 : CertTree := (.branch false t16238 [(0,t16239),(2,t16240),(4,t16241),(6,t16242),(7,t16243)])
theorem t5628_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,0,0,4,5] [] [] t5628 = true := by
  dsimp only [t5628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16238_ok,t16239_ok,t16240_ok,t16241_ok,t16242_ok,t16243_ok]
  decide +kernel
def t5627 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t5627_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,0,5,4,0] [] [] t5627 = true := by
  decide +kernel
def t5626 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t5626_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,5,0,4,0] [] [] t5626 = true := by
  decide +kernel
def t5625 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t5625_ok : checkTreeNode 11 72 6 [0,3,0,1,5,2,0,0,4,0] [] [] t5625 = true := by
  decide +kernel
def t5624 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5624_ok : checkTreeNode 11 72 6 [0,3,5,1,0,2,0,0,4,0] [] [] t5624 = true := by
  decide +kernel
def t5623 : CertTree := (.branch false t16232 [(2,t16233),(4,t16234),(6,t16235),(7,t16236),(9,t16237)])
theorem t5623_ok : checkTreeNode 11 72 6 [5,3,0,1,0,2,0,0,4,0] [] [] t5623 = true := by
  dsimp only [t5623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16232_ok,t16233_ok,t16234_ok,t16235_ok,t16236_ok,t16237_ok]
  decide +kernel
def t5622 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5622_ok : checkTreeNode 11 72 6 [0,3,0,1,0,2,0,0,4,0] [5] [] t5622 = true := by
  decide +kernel
def t5621 : CertTree := (.branch false t16226 [(2,t16227),(4,t16228),(6,t16229),(7,t16230),(8,t16231)])
theorem t5621_ok : checkTreeNode 11 72 6 [4,3,0,1,0,2,0,0,0,5] [] [] t5621 = true := by
  dsimp only [t5621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16226_ok,t16227_ok,t16228_ok,t16229_ok,t16230_ok,t16231_ok]
  decide +kernel
def t5620 : CertTree := (.branch false t16220 [(2,t16221),(4,t16222),(6,t16223),(7,t16224),(9,t16225)])
theorem t5620_ok : checkTreeNode 11 72 6 [4,3,0,1,0,2,0,0,5,0] [] [] t5620 = true := by
  dsimp only [t5620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16220_ok,t16221_ok,t16222_ok,t16223_ok,t16224_ok,t16225_ok]
  decide +kernel
def t5619 : CertTree := (.dual 10000 [(227,p 0x2aa94941528e622414834618830c2),(455,p 0x2aa94941528e622394834518828c2),(454,p 0x2aa94941320e61a314824418820c2),(2273,p 0x2a4a52),(2955,p 0x5294)] [])
theorem t5619_ok : checkTreeNode 11 72 6 [4,3,0,1,0,2,0,5,0,0] [] [] t5619 = true := by
  decide +kernel
def t5618 : CertTree := (.conflictDup 0 2 5 7)
theorem t5618_ok : checkTreeNode 11 72 6 [4,3,0,1,0,2,5,0,0,0] [] [] t5618 = true := by
  decide +kernel
def t5617 : CertTree := (.conflictDup 0 2 4 6)
theorem t5617_ok : checkTreeNode 11 72 6 [4,3,0,1,5,2,0,0,0,0] [] [] t5617 = true := by
  decide +kernel
def t5616 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t5616_ok : checkTreeNode 11 72 6 [4,3,5,1,0,2,0,0,0,0] [] [] t5616 = true := by
  decide +kernel
def t5615 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t5615_ok : checkTreeNode 11 72 6 [4,3,0,1,0,2,0,0,0,0] [5] [] t5615 = true := by
  decide +kernel
def t1521 : CertTree := (.branch false t5629 [(0,t5630),(2,t5631),(4,t5632),(6,t5633),(7,t5634),(8,t5635)])
theorem t1521_ok : checkTreeNode 11 72 5 [0,3,0,1,0,2,0,0,0,4] [] [] t1521 = true := by
  dsimp only [t1521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5629_ok,t5630_ok,t5631_ok,t5632_ok,t5633_ok,t5634_ok,t5635_ok]
  decide +kernel
def t1520 : CertTree := (.branch false t5622 [(0,t5623),(2,t5624),(4,t5625),(6,t5626),(7,t5627),(9,t5628)])
theorem t1520_ok : checkTreeNode 11 72 5 [0,3,0,1,0,2,0,0,4,0] [] [] t1520 = true := by
  dsimp only [t1520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5622_ok,t5623_ok,t5624_ok,t5625_ok,t5626_ok,t5627_ok,t5628_ok]
  decide +kernel
def t1519 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1519_ok : checkTreeNode 11 72 5 [0,3,0,1,0,2,0,4,0,0] [] [] t1519 = true := by
  decide +kernel
def t1518 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t1518_ok : checkTreeNode 11 72 5 [0,3,0,1,0,2,4,0,0,0] [] [] t1518 = true := by
  decide +kernel
def t1517 : CertTree := (.dual 30 [(1,p 0x55555528e610728739068a310b),(2,p 0x2aaaaa9073073945883109),(2,p 0x155553c73983863107),(1,p 0x1529290e7385),(9,p 0x14a503)] [])
theorem t1517_ok : checkTreeNode 11 72 5 [0,3,0,1,4,2,0,0,0,0] [] [] t1517 = true := by
  decide +kernel
def t1516 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a30a510b),(2,p 0x2aaaaa90730f18a40a5189),(2,p 0x155553c739868a5207),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t1516_ok : checkTreeNode 11 72 5 [0,3,4,1,0,2,0,0,0,0] [] [] t1516 = true := by
  decide +kernel
def t1515 : CertTree := (.branch false t5615 [(2,t5616),(4,t5617),(6,t5618),(7,t5619),(8,t5620),(9,t5621)])
theorem t1515_ok : checkTreeNode 11 72 5 [4,3,0,1,0,2,0,0,0,0] [] [] t1515 = true := by
  dsimp only [t1515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5615_ok,t5616_ok,t5617_ok,t5618_ok,t5619_ok,t5620_ok,t5621_ok]
  decide +kernel
def t1514 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44729068a310b),(2,p 0xaaaaaa41cc3c62905883109),(2,p 0xaaaa9e39cc3452903863107),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t1514_ok : checkTreeNode 11 72 5 [0,3,0,1,0,2,0,0,0,0] [4] [] t1514 = true := by
  decide +kernel
def t280 : CertTree := (.dual 10001 [(159,p 0xaaaa94838a41878e520f3cf),(952,p 0xaaaa94838a41878e520d249),(1111,p 0x2a4a52145),(2857,p 0x14a503)] [])
theorem t280_ok : checkTreeNode 11 72 4 [0,0,0,1,0,2,3,0,0,0] [] [] t280 = true := by
  decide +kernel
def t279 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc20e50e720d2cb),(2,p 0x55555520e60e728b249),(2,p 0x2aaaa78e73071c7),(1,p 0x54a4a439ce145),(9,p 0x14a503)] [])
theorem t279_ok : checkTreeNode 11 72 4 [0,0,0,1,3,2,0,0,0,0] [] [] t279 = true := by
  decide +kernel
def t278 : CertTree := (.dual 10003 [(53,p 0xaaaaaa49cc3c7290394634d),(263,p 0xaaaaaa41cc3c62903146249),(947,p 0xaaaaaa41cc3c62902946249),(53,p 0xaaaaa641cc3c62902946249),(263,p 0xaaaa9e39cc3462902946249),(158,p 0xa94948739c294a145),(316,p 0xa929483),(2947,p 0x14a503)] [])
theorem t278_ok : checkTreeNode 11 72 4 [0,0,3,1,0,2,0,0,0,0] [] [] t278 = true := by
  decide +kernel
def t277 : CertTree := (.branch false t1514 [(0,t1515),(2,t1516),(4,t1517),(6,t1518),(7,t1519),(8,t1520),(9,t1521)])
theorem t277_ok : checkTreeNode 11 72 4 [0,3,0,1,0,2,0,0,0,0] [] [] t277 = true := by
  dsimp only [t277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1514_ok,t1515_ok,t1516_ok,t1517_ok,t1518_ok,t1519_ok,t1520_ok,t1521_ok]
  decide +kernel
end Pure11L72
