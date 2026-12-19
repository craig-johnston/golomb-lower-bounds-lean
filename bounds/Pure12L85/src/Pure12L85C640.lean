import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198711 : CertTree := (.conflictDup 4 6 7 9)
theorem t198711_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,11,13,6,4,5] [] [] t198711 = true := by
  decide +kernel
def t198710 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t198710_ok : checkTreeNode 12 85 14 [2,1,13,8,12,7,11,0,6,4,5] [] [] t198710 = true := by
  decide +kernel
def t198709 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198709_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,11,0,6,4,5] [13] [] t198709 = true := by
  decide +kernel
def t180087 : CertTree := (.conflictDup 5 7 7 9)
theorem t180087_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,11,12,6,4,5] [] [] t180087 = true := by
  decide +kernel
def t180086 : CertTree := (.branch false t198709 [(2,t198710),(7,t198711)])
theorem t180086_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,11,0,6,4,5] [] [] t180086 = true := by
  dsimp only [t180086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198709_ok,t198710_ok,t198711_ok]
  decide +kernel
def t180085 : CertTree := (.conflictDup 0 3 8 11)
theorem t180085_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,11,0,6,4,5] [] [] t180085 = true := by
  decide +kernel
def t180084 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180084_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,11,0,6,4,5] [12] [] t180084 = true := by
  decide +kernel
def t148333 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t148333_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,0,11,6,4,5] [] [] t148333 = true := by
  decide +kernel
def t148332 : CertTree := (.branch false t180084 [(2,t180085),(4,t180086),(7,t180087)])
theorem t148332_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,11,0,6,4,5] [] [] t148332 = true := by
  dsimp only [t148332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180084_ok,t180085_ok,t180086_ok,t180087_ok]
  decide +kernel
def t148331 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t148331_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,0,0,6,4,5] [] [] t148331 = true := by
  decide +kernel
def t148330 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t148330_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,0,0,6,4,5] [] [] t148330 = true := by
  decide +kernel
def t148329 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t148329_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,0,0,6,4,5] [11] [] t148329 = true := by
  decide +kernel
def t108601 : CertTree := (.conflictDup 6 8 8 11)
theorem t108601_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,10,9,7,8,4] [] [] t108601 = true := by
  decide +kernel
def t108600 : CertTree := (.conflictDup 4 6 7 9)
theorem t108600_ok : checkTreeNode 12 85 11 [2,1,0,5,6,10,0,9,7,8,4] [] [] t108600 = true := by
  decide +kernel
def t108599 : CertTree := (.conflictDup 2 4 8 10)
theorem t108599_ok : checkTreeNode 12 85 11 [2,1,10,5,6,0,0,9,7,8,4] [] [] t108599 = true := by
  decide +kernel
def t108598 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108598_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,0,9,7,8,4] [10] [] t108598 = true := by
  decide +kernel
def t108597 : CertTree := (.conflictDup 6 8 8 11)
theorem t108597_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,9,10,7,8,4] [] [] t108597 = true := by
  decide +kernel
def t108596 : CertTree := (.conflictDup 5 7 8 11)
theorem t108596_ok : checkTreeNode 12 85 11 [2,1,0,5,6,10,9,0,7,8,4] [] [] t108596 = true := by
  decide +kernel
def t108595 : CertTree := (.conflictDup 2 4 8 10)
theorem t108595_ok : checkTreeNode 12 85 11 [2,1,10,5,6,0,9,0,7,8,4] [] [] t108595 = true := by
  decide +kernel
def t108594 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108594_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,9,0,7,8,4] [10] [] t108594 = true := by
  decide +kernel
def t108593 : CertTree := (.conflictDup 6 8 8 10)
theorem t108593_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,10,7,9,8,4] [] [] t108593 = true := by
  decide +kernel
def t108592 : CertTree := (.conflictDup 3 6 8 11)
theorem t108592_ok : checkTreeNode 12 85 11 [2,1,0,5,6,10,0,7,9,8,4] [] [] t108592 = true := by
  decide +kernel
def t108591 : CertTree := (.conflictDup 2 5 8 11)
theorem t108591_ok : checkTreeNode 12 85 11 [2,1,10,5,6,0,0,7,9,8,4] [] [] t108591 = true := by
  decide +kernel
def t108590 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108590_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,0,7,9,8,4] [10] [] t108590 = true := by
  decide +kernel
def t108589 : CertTree := (.conflictDup 6 8 8 10)
theorem t108589_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,7,10,9,8,4] [] [] t108589 = true := by
  decide +kernel
def t108588 : CertTree := (.conflictDup 3 6 8 11)
theorem t108588_ok : checkTreeNode 12 85 11 [2,1,0,5,6,10,7,0,9,8,4] [] [] t108588 = true := by
  decide +kernel
def t108587 : CertTree := (.conflictDup 2 5 8 11)
theorem t108587_ok : checkTreeNode 12 85 11 [2,1,10,5,6,0,7,0,9,8,4] [] [] t108587 = true := by
  decide +kernel
def t108586 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108586_ok : checkTreeNode 12 85 11 [2,1,0,5,6,0,7,0,9,8,4] [10] [] t108586 = true := by
  decide +kernel
def t108585 : CertTree := (.branch false t148329 [(2,t148330),(4,t148331),(6,t148332),(7,t148333)])
theorem t108585_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,0,0,6,4,5] [] [] t108585 = true := by
  dsimp only [t108585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148329_ok,t148330_ok,t148331_ok,t148332_ok,t148333_ok]
  decide +kernel
def t70536 : CertTree := (.branch false t108598 [(2,t108599),(5,t108600),(6,t108601)])
theorem t70536_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,0,9,7,8,4] [] [] t70536 = true := by
  dsimp only [t70536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108598_ok,t108599_ok,t108600_ok,t108601_ok]
  decide +kernel
def t70535 : CertTree := (.branch false t108594 [(2,t108595),(5,t108596),(7,t108597)])
theorem t70535_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,9,0,7,8,4] [] [] t70535 = true := by
  dsimp only [t70535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108594_ok,t108595_ok,t108596_ok,t108597_ok]
  decide +kernel
def t70534 : CertTree := (.conflictDup 4 6 8 10)
theorem t70534_ok : checkTreeNode 12 85 10 [2,1,0,5,6,9,0,0,7,8,4] [] [] t70534 = true := by
  decide +kernel
def t70533 : CertTree := (.conflictDup 0 3 9 11)
theorem t70533_ok : checkTreeNode 12 85 10 [2,1,9,5,6,0,0,0,7,8,4] [] [] t70533 = true := by
  decide +kernel
def t70532 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t70532_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,0,0,7,8,4] [9] [] t70532 = true := by
  decide +kernel
def t70531 : CertTree := (.branch false t108590 [(2,t108591),(5,t108592),(6,t108593)])
theorem t70531_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,0,7,9,8,4] [] [] t70531 = true := by
  dsimp only [t70531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108590_ok,t108591_ok,t108592_ok,t108593_ok]
  decide +kernel
def t70530 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70530_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,9,7,0,8,4] [] [] t70530 = true := by
  decide +kernel
def t70529 : CertTree := (.dual 12 [(1,p 0x5cb4a0b92730839441c834618830c2)] [])
theorem t70529_ok : checkTreeNode 12 85 10 [2,1,0,5,6,9,0,7,0,8,4] [] [] t70529 = true := by
  decide +kernel
def t70528 : CertTree := (.conflictDup 0 3 9 11)
theorem t70528_ok : checkTreeNode 12 85 10 [2,1,9,5,6,0,0,7,0,8,4] [] [] t70528 = true := by
  decide +kernel
def t70527 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70527_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,0,7,0,8,4] [9] [] t70527 = true := by
  decide +kernel
def t70526 : CertTree := (.branch false t108586 [(2,t108587),(5,t108588),(7,t108589)])
theorem t70526_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,7,0,9,8,4] [] [] t70526 = true := by
  dsimp only [t70526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108586_ok,t108587_ok,t108588_ok,t108589_ok]
  decide +kernel
def t70525 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70525_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,7,9,0,8,4] [] [] t70525 = true := by
  decide +kernel
def t70524 : CertTree := (.dual 12 [(1,p 0x5d72d07128308414420834618830c2)] [])
theorem t70524_ok : checkTreeNode 12 85 10 [2,1,0,5,6,9,7,0,0,8,4] [] [] t70524 = true := by
  decide +kernel
def t70523 : CertTree := (.conflictDup 0 3 9 11)
theorem t70523_ok : checkTreeNode 12 85 10 [2,1,9,5,6,0,7,0,0,8,4] [] [] t70523 = true := by
  decide +kernel
def t70522 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70522_ok : checkTreeNode 12 85 10 [2,1,0,5,6,0,7,0,0,8,4] [9] [] t70522 = true := by
  decide +kernel
def t70521 : CertTree := (.advance 8 10 t108585)
theorem t70521_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,0,6,4,5] [] [] t70521 = true := by
  dsimp only [t70521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108585_ok]
  decide +kernel
def t37941 : CertTree := (.branch false t70532 [(2,t70533),(5,t70534),(6,t70535),(7,t70536)])
theorem t37941_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,0,0,7,8,4] [] [] t37941 = true := by
  dsimp only [t37941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70532_ok,t70533_ok,t70534_ok,t70535_ok,t70536_ok]
  decide +kernel
def t37940 : CertTree := (.dual 10000 [(741,p 0x172d4916a4154c831439882c518828c2),(370,p 0x172d4916a41344731439882c518828c2),(741,p 0xa528318c)] [])
theorem t37940_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,0,8,7,0,4] [] [] t37940 = true := by
  decide +kernel
def t37939 : CertTree := (.dual 10000 [(741,p 0x172d492e520e4c831439882c518828c2),(370,p 0x172d492e4a0e44731439882c518828c2),(741,p 0xa528318c)] [])
theorem t37939_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,8,0,7,0,4] [] [] t37939 = true := by
  decide +kernel
def t37938 : CertTree := (.dual 33 [(2,p 0x172d492eb92730939441c834618830c2),(1,p 0x172d492e990730739439c82c518828c2)] [])
theorem t37938_ok : checkTreeNode 12 85 9 [2,1,0,5,6,8,0,0,7,0,4] [] [] t37938 = true := by
  decide +kernel
def t37937 : CertTree := (.conflictDup 0 3 3 5)
theorem t37937_ok : checkTreeNode 12 85 9 [2,1,8,5,6,0,0,0,7,0,4] [] [] t37937 = true := by
  decide +kernel
def t37936 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t37936_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,0,0,7,0,4] [8] [] t37936 = true := by
  decide +kernel
def t37935 : CertTree := (.branch false t70527 [(2,t70528),(5,t70529),(6,t70530),(8,t70531)])
theorem t37935_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,0,7,0,8,4] [] [] t37935 = true := by
  dsimp only [t37935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70527_ok,t70528_ok,t70529_ok,t70530_ok,t70531_ok]
  decide +kernel
def t37934 : CertTree := (.dual 10000 [(741,p 0x172d4916a4154c831439882c518828c2),(370,p 0x172d4916a41344731439882c518828c2),(741,p 0xa528318c)] [])
theorem t37934_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,0,7,8,0,4] [] [] t37934 = true := by
  decide +kernel
def t37933 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t37933_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,8,7,0,0,4] [] [] t37933 = true := by
  decide +kernel
def t37932 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t37932_ok : checkTreeNode 12 85 9 [2,1,0,5,6,8,0,7,0,0,4] [] [] t37932 = true := by
  decide +kernel
def t37931 : CertTree := (.conflictDup 0 3 3 5)
theorem t37931_ok : checkTreeNode 12 85 9 [2,1,8,5,6,0,0,7,0,0,4] [] [] t37931 = true := by
  decide +kernel
def t37930 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t37930_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,0,7,0,0,4] [8] [] t37930 = true := by
  decide +kernel
def t37929 : CertTree := (.branch false t70522 [(2,t70523),(5,t70524),(7,t70525),(8,t70526)])
theorem t37929_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,7,0,0,8,4] [] [] t37929 = true := by
  dsimp only [t37929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70522_ok,t70523_ok,t70524_ok,t70525_ok,t70526_ok]
  decide +kernel
def t37928 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t37928_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,7,0,8,0,4] [] [] t37928 = true := by
  decide +kernel
def t37927 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t37927_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,7,8,0,0,4] [] [] t37927 = true := by
  decide +kernel
def t37926 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t37926_ok : checkTreeNode 12 85 9 [2,1,0,5,6,8,7,0,0,0,4] [] [] t37926 = true := by
  decide +kernel
def t37925 : CertTree := (.conflictDup 0 3 3 5)
theorem t37925_ok : checkTreeNode 12 85 9 [2,1,8,5,6,0,7,0,0,0,4] [] [] t37925 = true := by
  decide +kernel
def t37924 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t37924_ok : checkTreeNode 12 85 9 [2,1,0,5,6,0,7,0,0,0,4] [8] [] t37924 = true := by
  decide +kernel
def t37923 : CertTree := (.conflictDup 6 8 8 11)
theorem t37923_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,8,6,4,5] [] [] t37923 = true := by
  decide +kernel
def t37922 : CertTree := (.conflictDup 5 7 8 11)
theorem t37922_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,0,6,4,5] [] [] t37922 = true := by
  decide +kernel
def t37921 : CertTree := (.dual 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t37921_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,0,6,4,5] [] [] t37921 = true := by
  decide +kernel
def t37920 : CertTree := (.dual 10002 [(1667,p 0x54941c79a294824418820c2),(1666,p 0x21081a294a),(3334,p 0x1a294a)] [])
theorem t37920_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,0,6,4,5] [] [] t37920 = true := by
  decide +kernel
def t37919 : CertTree := (.conflictDup 1 3 9 11)
theorem t37919_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,0,6,4,5] [] [] t37919 = true := by
  decide +kernel
def t37918 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37918_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,0,6,4,5] [8] [] t37918 = true := by
  decide +kernel
def t37917 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37917_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,8,6,4,5] [] [] t37917 = true := by
  decide +kernel
def t37916 : CertTree := (.conflictDup 5 7 8 11)
theorem t37916_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,0,6,4,5] [] [] t37916 = true := by
  decide +kernel
def t37915 : CertTree := (.conflictDup 4 6 8 11)
theorem t37915_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,0,6,4,5] [] [] t37915 = true := by
  decide +kernel
def t37914 : CertTree := (.advance 9 11 t70521)
theorem t37914_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,0,6,4,5] [] [] t37914 = true := by
  dsimp only [t37914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70521_ok]
  decide +kernel
def t37913 : CertTree := (.conflictDup 1 3 9 11)
theorem t37913_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,0,6,4,5] [] [] t37913 = true := by
  decide +kernel
def t37912 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37912_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,0,6,4,5] [8] [] t37912 = true := by
  decide +kernel
def t37911 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37911_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,8,6,4,5] [] [] t37911 = true := by
  decide +kernel
def t37910 : CertTree := (.dual 10000 [(1667,p 0x54841c78c628b1c318818c2),(1666,p 0x942078c628b1c318818c2),(3334,p 0x2108)] [])
theorem t37910_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,0,6,4,5] [] [] t37910 = true := by
  decide +kernel
def t37909 : CertTree := (.conflictDup 4 6 8 11)
theorem t37909_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,0,6,4,5] [] [] t37909 = true := by
  decide +kernel
def t37908 : CertTree := (.conflictDup 3 5 8 11)
theorem t37908_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,0,6,4,5] [] [] t37908 = true := by
  decide +kernel
def t37907 : CertTree := (.conflictDup 1 3 9 11)
theorem t37907_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,0,6,4,5] [] [] t37907 = true := by
  decide +kernel
def t37906 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37906_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,0,6,4,5] [8] [] t37906 = true := by
  decide +kernel
def t19049 : CertTree := (.conflictDup 3 5 9 11)
theorem t19049_ok : checkTreeNode 12 85 8 [2,1,0,5,6,0,0,0,0,7,4] [] [] t19049 = true := by
  decide +kernel
def t19048 : CertTree := (.branch false t37936 [(2,t37937),(5,t37938),(6,t37939),(7,t37940),(9,t37941)])
theorem t19048_ok : checkTreeNode 12 85 8 [2,1,0,5,6,0,0,0,7,0,4] [] [] t19048 = true := by
  dsimp only [t19048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37936_ok,t37937_ok,t37938_ok,t37939_ok,t37940_ok,t37941_ok]
  decide +kernel
def t19047 : CertTree := (.branch false t37930 [(2,t37931),(5,t37932),(6,t37933),(8,t37934),(9,t37935)])
theorem t19047_ok : checkTreeNode 12 85 8 [2,1,0,5,6,0,0,7,0,0,4] [] [] t19047 = true := by
  dsimp only [t19047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37930_ok,t37931_ok,t37932_ok,t37933_ok,t37934_ok,t37935_ok]
  decide +kernel
def t19046 : CertTree := (.branch false t37924 [(2,t37925),(5,t37926),(7,t37927),(8,t37928),(9,t37929)])
theorem t19046_ok : checkTreeNode 12 85 8 [2,1,0,5,6,0,7,0,0,0,4] [] [] t19046 = true := by
  dsimp only [t19046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37924_ok,t37925_ok,t37926_ok,t37927_ok,t37928_ok,t37929_ok]
  decide +kernel
def t19045 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t19045_ok : checkTreeNode 12 85 8 [2,1,0,5,6,7,0,0,0,0,4] [] [] t19045 = true := by
  decide +kernel
def t19044 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t19044_ok : checkTreeNode 12 85 8 [2,1,7,5,6,0,0,0,0,0,4] [] [] t19044 = true := by
  decide +kernel
def t19043 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t19043_ok : checkTreeNode 12 85 8 [2,1,0,5,6,0,0,0,0,0,4] [7] [] t19043 = true := by
  decide +kernel
def t19042 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19042_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,7,6,4,5] [] [] t19042 = true := by
  decide +kernel
def t19041 : CertTree := (.branch false t37918 [(2,t37919),(3,t37920),(4,t37921),(5,t37922),(7,t37923)])
theorem t19041_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,0,6,4,5] [] [] t19041 = true := by
  dsimp only [t19041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37918_ok,t37919_ok,t37920_ok,t37921_ok,t37922_ok,t37923_ok]
  decide +kernel
def t19040 : CertTree := (.branch false t37912 [(2,t37913),(3,t37914),(4,t37915),(6,t37916),(7,t37917)])
theorem t19040_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,0,6,4,5] [] [] t19040 = true := by
  dsimp only [t19040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37912_ok,t37913_ok,t37914_ok,t37915_ok,t37916_ok,t37917_ok]
  decide +kernel
def t19039 : CertTree := (.branch false t37906 [(2,t37907),(3,t37908),(5,t37909),(6,t37910),(7,t37911)])
theorem t19039_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,0,6,4,5] [] [] t19039 = true := by
  dsimp only [t19039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37906_ok,t37907_ok,t37908_ok,t37909_ok,t37910_ok,t37911_ok]
  decide +kernel
def t19038 : CertTree := (.dual 10002 [(1667,p 0xaa279a294824418820c2),(3333,p 0x2279a294a),(1667,p 0x79a294a)] [])
theorem t19038_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,0,6,4,5] [] [] t19038 = true := by
  decide +kernel
def t19037 : CertTree := (.conflictDup 0 3 8 10)
theorem t19037_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,0,6,4,5] [] [] t19037 = true := by
  decide +kernel
def t19036 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t19036_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,0,6,4,5] [7] [] t19036 = true := by
  decide +kernel
def t8846 : CertTree := (.branch false t19043 [(2,t19044),(5,t19045),(6,t19046),(7,t19047),(8,t19048),(9,t19049)])
theorem t8846_ok : checkTreeNode 12 85 7 [2,1,0,5,6,0,0,0,0,0,4] [] [] t8846 = true := by
  dsimp only [t8846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19043_ok,t19044_ok,t19045_ok,t19046_ok,t19047_ok,t19048_ok,t19049_ok]
  decide +kernel
def t8845 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t8845_ok : checkTreeNode 12 85 7 [2,1,6,5,0,0,0,0,0,0,4] [] [] t8845 = true := by
  decide +kernel
def t8844 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t8844_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,0,0,0,0,4] [6] [] t8844 = true := by
  decide +kernel
def t8843 : CertTree := (.branch false t19036 [(2,t19037),(3,t19038),(4,t19039),(5,t19040),(6,t19041),(7,t19042)])
theorem t8843_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,6,4,5] [] [] t8843 = true := by
  dsimp only [t8843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19036_ok,t19037_ok,t19038_ok,t19039_ok,t19040_ok,t19041_ok,t19042_ok]
  decide +kernel
end Pure12L85
