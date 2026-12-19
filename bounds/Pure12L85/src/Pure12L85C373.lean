import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209744 : CertTree := (.conflictDup 5 7 7 9)
theorem t209744_ok : checkTreeNode 12 85 16 [1,7,0,4,6,13,5,15,3,9,2] [] [] t209744 = true := by
  decide +kernel
def t209743 : CertTree := (.conflictDup 2 4 4 6)
theorem t209743_ok : checkTreeNode 12 85 16 [1,7,15,4,6,13,5,0,3,9,2] [] [] t209743 = true := by
  decide +kernel
def t209742 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209742_ok : checkTreeNode 12 85 16 [1,7,0,4,6,13,5,0,3,9,2] [15] [] t209742 = true := by
  decide +kernel
def t209741 : CertTree := (.conflictDup 4 7 7 10)
theorem t209741_ok : checkTreeNode 12 85 16 [1,6,0,4,12,9,5,15,3,8,2] [] [] t209741 = true := by
  decide +kernel
def t209740 : CertTree := (.conflictDup 0 4 4 7)
theorem t209740_ok : checkTreeNode 12 85 16 [1,6,15,4,12,9,5,0,3,8,2] [] [] t209740 = true := by
  decide +kernel
def t209739 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209739_ok : checkTreeNode 12 85 16 [1,6,0,4,12,9,5,0,3,8,2] [15] [] t209739 = true := by
  decide +kernel
def t209738 : CertTree := (.conflictDup 1 3 7 9)
theorem t209738_ok : checkTreeNode 12 85 16 [1,6,12,4,0,9,5,15,3,8,2] [] [] t209738 = true := by
  decide +kernel
def t209737 : CertTree := (.conflictDup 0 3 3 5)
theorem t209737_ok : checkTreeNode 12 85 16 [1,6,12,4,15,9,5,0,3,8,2] [] [] t209737 = true := by
  decide +kernel
def t209736 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209736_ok : checkTreeNode 12 85 16 [1,6,12,4,0,9,5,0,3,8,2] [15] [] t209736 = true := by
  decide +kernel
def t206285 : CertTree := (.conflictDup 1 3 7 11)
theorem t206285_ok : checkTreeNode 12 85 15 [1,11,13,4,0,6,9,14,3,5,2] [] [] t206285 = true := by
  decide +kernel
def t206284 : CertTree := (.conflictDup 0 4 4 7)
theorem t206284_ok : checkTreeNode 12 85 15 [1,11,13,4,14,6,9,0,3,5,2] [] [] t206284 = true := by
  decide +kernel
def t206283 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206283_ok : checkTreeNode 12 85 15 [1,11,13,4,0,6,9,0,3,5,2] [14] [] t206283 = true := by
  decide +kernel
def t206282 : CertTree := (.branch false t209742 [(2,t209743),(7,t209744)])
theorem t206282_ok : checkTreeNode 12 85 15 [1,7,0,4,6,13,5,0,3,9,2] [] [] t206282 = true := by
  dsimp only [t206282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209742_ok,t209743_ok,t209744_ok]
  decide +kernel
def t206281 : CertTree := (.branch false t209739 [(2,t209740),(7,t209741)])
theorem t206281_ok : checkTreeNode 12 85 15 [1,6,0,4,12,9,5,0,3,8,2] [] [] t206281 = true := by
  dsimp only [t206281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209739_ok,t209740_ok,t209741_ok]
  decide +kernel
def t206280 : CertTree := (.branch false t209736 [(4,t209737),(7,t209738)])
theorem t206280_ok : checkTreeNode 12 85 15 [1,6,12,4,0,9,5,0,3,8,2] [] [] t206280 = true := by
  dsimp only [t206280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209736_ok,t209737_ok,t209738_ok]
  decide +kernel
def t196860 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t196860_ok : checkTreeNode 12 85 14 [1,11,0,4,0,6,9,13,3,5,2] [] [] t196860 = true := by
  decide +kernel
def t196859 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t196859_ok : checkTreeNode 12 85 14 [1,11,0,4,13,6,9,0,3,5,2] [] [] t196859 = true := by
  decide +kernel
def t196858 : CertTree := (.branch false t206283 [(4,t206284),(7,t206285)])
theorem t196858_ok : checkTreeNode 12 85 14 [1,11,13,4,0,6,9,0,3,5,2] [] [] t196858 = true := by
  dsimp only [t196858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206283_ok,t206284_ok,t206285_ok]
  decide +kernel
def t196857 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196857_ok : checkTreeNode 12 85 14 [1,11,0,4,0,6,9,0,3,5,2] [13] [] t196857 = true := by
  decide +kernel
def t196856 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t196856_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,5,13,3,9,2] [] [] t196856 = true := by
  decide +kernel
def t196855 : CertTree := (.advance 8 11 t206282)
theorem t196855_ok : checkTreeNode 12 85 14 [1,7,0,4,6,13,5,0,3,9,2] [] [] t196855 = true := by
  dsimp only [t196855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206282_ok]
  decide +kernel
def t196854 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t196854_ok : checkTreeNode 12 85 14 [1,7,13,4,6,0,5,0,3,9,2] [] [] t196854 = true := by
  decide +kernel
def t196853 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196853_ok : checkTreeNode 12 85 14 [1,7,0,4,6,0,5,0,3,9,2] [13] [] t196853 = true := by
  decide +kernel
def t196852 : CertTree := (.advance 5 7 t206281)
theorem t196852_ok : checkTreeNode 12 85 14 [1,6,0,4,12,9,5,0,3,8,2] [] [] t196852 = true := by
  dsimp only [t196852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206281_ok]
  decide +kernel
def t196851 : CertTree := (.advance 5 7 t206280)
theorem t196851_ok : checkTreeNode 12 85 14 [1,6,12,4,0,9,5,0,3,8,2] [] [] t196851 = true := by
  dsimp only [t196851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206280_ok]
  decide +kernel
def t176850 : CertTree := (.branch false t196857 [(2,t196858),(4,t196859),(7,t196860)])
theorem t176850_ok : checkTreeNode 12 85 13 [1,11,0,4,0,6,9,0,3,5,2] [] [] t176850 = true := by
  dsimp only [t176850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196857_ok,t196858_ok,t196859_ok,t196860_ok]
  decide +kernel
def t176849 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t176849_ok : checkTreeNode 12 85 13 [1,0,9,4,0,6,11,12,3,5,2] [] [] t176849 = true := by
  decide +kernel
def t176848 : CertTree := (.dual 8 [(1,p 0x2e4a0e2106122082),(1,p 0x21080a1082)] [])
theorem t176848_ok : checkTreeNode 12 85 13 [1,0,9,4,12,6,11,0,3,5,2] [] [] t176848 = true := by
  decide +kernel
def t176847 : CertTree := (.conflictDup 0 2 2 4)
theorem t176847_ok : checkTreeNode 12 85 13 [1,12,9,4,0,6,11,0,3,5,2] [] [] t176847 = true := by
  decide +kernel
def t176846 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t176846_ok : checkTreeNode 12 85 13 [1,0,9,4,0,6,11,0,3,5,2] [12] [] t176846 = true := by
  decide +kernel
def t176845 : CertTree := (.branch false t196853 [(2,t196854),(5,t196855),(7,t196856)])
theorem t176845_ok : checkTreeNode 12 85 13 [1,7,0,4,6,0,5,0,3,9,2] [] [] t176845 = true := by
  dsimp only [t176845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196853_ok,t196854_ok,t196855_ok,t196856_ok]
  decide +kernel
def t176844 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t176844_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,5,12,3,8,2] [] [] t176844 = true := by
  decide +kernel
def t176843 : CertTree := (.advance 8 11 t196852)
theorem t176843_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,5,0,3,8,2] [] [] t176843 = true := by
  dsimp only [t176843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196852_ok]
  decide +kernel
def t176842 : CertTree := (.advance 8 11 t196851)
theorem t176842_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,5,0,3,8,2] [] [] t176842 = true := by
  dsimp only [t176842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196851_ok]
  decide +kernel
def t176841 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176841_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,5,0,3,8,2] [12] [] t176841 = true := by
  decide +kernel
def t143619 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t143619_ok : checkTreeNode 12 85 12 [1,0,0,4,0,6,9,11,3,5,2] [] [] t143619 = true := by
  decide +kernel
def t143618 : CertTree := (.conflictDup 3 5 5 7)
theorem t143618_ok : checkTreeNode 12 85 12 [1,0,0,4,11,6,9,0,3,5,2] [] [] t143618 = true := by
  decide +kernel
def t143617 : CertTree := (.conflictDup 2 4 5 7)
theorem t143617_ok : checkTreeNode 12 85 12 [1,0,11,4,0,6,9,0,3,5,2] [] [] t143617 = true := by
  decide +kernel
def t143616 : CertTree := (.advance 0 2 t176850)
theorem t143616_ok : checkTreeNode 12 85 12 [1,11,0,4,0,6,9,0,3,5,2] [] [] t143616 = true := by
  dsimp only [t143616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176850_ok]
  decide +kernel
def t143615 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t143615_ok : checkTreeNode 12 85 12 [1,0,0,4,0,6,9,0,3,5,2] [11] [] t143615 = true := by
  decide +kernel
def t143614 : CertTree := (.dual 10000 [(234,p 0x172ce61e394818a3122082),(351,p 0x151ce61e314814a3122082),(351,p 0x131ce61e314814a30e1882),(204,p 0x98e730f18a40e1882),(410,p 0x78e730d14a40e1882),(175,p 0x78e730d14a40a1082),(1140,p 0x39ce14a50a1082)] [])
theorem t143614_ok : checkTreeNode 12 85 12 [1,0,9,4,0,6,0,11,3,5,2] [] [] t143614 = true := by
  decide +kernel
def t143613 : CertTree := (.branch false t176846 [(1,t176847),(4,t176848),(7,t176849)])
theorem t143613_ok : checkTreeNode 12 85 12 [1,0,9,4,0,6,11,0,3,5,2] [] [] t143613 = true := by
  dsimp only [t143613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176846_ok,t176847_ok,t176848_ok,t176849_ok]
  decide +kernel
def t143612 : CertTree := (.dual 16 [(2,p 0xba641cc1ce5122082),(1,p 0x4cf1ce60e1882)] [])
theorem t143612_ok : checkTreeNode 12 85 12 [1,0,9,4,11,6,0,0,3,5,2] [] [] t143612 = true := by
  decide +kernel
def t143611 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t143611_ok : checkTreeNode 12 85 12 [1,11,9,4,0,6,0,0,3,5,2] [] [] t143611 = true := by
  decide +kernel
def t143610 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t143610_ok : checkTreeNode 12 85 12 [1,0,9,4,0,6,0,0,3,5,2] [11] [] t143610 = true := by
  decide +kernel
def t143609 : CertTree := (.advance 8 10 t176845)
theorem t143609_ok : checkTreeNode 12 85 12 [1,7,0,4,6,0,5,0,3,9,2] [] [] t143609 = true := by
  dsimp only [t143609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176845_ok]
  decide +kernel
def t143608 : CertTree := (.branch false t176841 [(2,t176842),(4,t176843),(7,t176844)])
theorem t143608_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,5,0,3,8,2] [] [] t143608 = true := by
  dsimp only [t143608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176841_ok,t176842_ok,t176843_ok,t176844_ok]
  decide +kernel
def t104478 : CertTree := (.branch false t143615 [(1,t143616),(2,t143617),(4,t143618),(7,t143619)])
theorem t104478_ok : checkTreeNode 12 85 11 [1,0,0,4,0,6,9,0,3,5,2] [] [] t104478 = true := by
  dsimp only [t104478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143615_ok,t143616_ok,t143617_ok,t143618_ok,t143619_ok]
  decide +kernel
def t104477 : CertTree := (.branch false t143610 [(1,t143611),(4,t143612),(6,t143613),(7,t143614)])
theorem t104477_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,0,0,3,5,2] [] [] t104477 = true := by
  dsimp only [t104477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143610_ok,t143611_ok,t143612_ok,t143613_ok,t143614_ok]
  decide +kernel
def t104476 : CertTree := (.conflictDup 4 6 8 11)
theorem t104476_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,5,0,3,10,2] [] [] t104476 = true := by
  decide +kernel
def t104475 : CertTree := (.conflictDup 3 5 7 9)
theorem t104475_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,5,10,3,0,2] [] [] t104475 = true := by
  decide +kernel
def t104474 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t104474_ok : checkTreeNode 12 85 11 [1,7,10,4,9,6,5,0,3,0,2] [] [] t104474 = true := by
  decide +kernel
def t104473 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104473_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,5,0,3,0,2] [10] [] t104473 = true := by
  decide +kernel
def t104472 : CertTree := (.advance 9 11 t143609)
theorem t104472_ok : checkTreeNode 12 85 11 [1,7,0,4,6,0,5,0,3,9,2] [] [] t104472 = true := by
  dsimp only [t104472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143609_ok]
  decide +kernel
def t104471 : CertTree := (.advance 8 10 t143608)
theorem t104471_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,5,0,3,8,2] [] [] t104471 = true := by
  dsimp only [t104471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143608_ok]
  decide +kernel
def t104470 : CertTree := (.conflictDup 5 7 7 9)
theorem t104470_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,5,10,3,9,2] [] [] t104470 = true := by
  decide +kernel
def t104469 : CertTree := (.conflictDup 3 5 8 11)
theorem t104469_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,5,0,3,9,2] [] [] t104469 = true := by
  decide +kernel
def t104468 : CertTree := (.conflictDup 2 4 8 11)
theorem t104468_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,5,0,3,9,2] [] [] t104468 = true := by
  decide +kernel
def t104467 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104467_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,5,0,3,9,2] [10] [] t104467 = true := by
  decide +kernel
def t104466 : CertTree := (.conflictDup 3 5 9 11)
theorem t104466_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,5,0,3,10,2] [] [] t104466 = true := by
  decide +kernel
def t104465 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t104465_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,5,10,3,0,2] [] [] t104465 = true := by
  decide +kernel
def t104464 : CertTree := (.conflictDup 2 4 5 7)
theorem t104464_ok : checkTreeNode 12 85 11 [1,6,10,4,8,9,5,0,3,0,2] [] [] t104464 = true := by
  decide +kernel
def t104463 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104463_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,5,0,3,0,2] [10] [] t104463 = true := by
  decide +kernel
def t66615 : CertTree := (.dual 10001 [(234,p 0x2e59cc3c72906922082),(351,p 0x2a39cc3c62905922082),(351,p 0x2639cc3c629058e1882),(204,p 0x2639cc3c629048e1882),(410,p 0x1e39cc34529048e1882),(146,p 0x1e39cc34529048a1082),(29,p 0x1e39cc34529038a1082),(1140,p 0xe738529438a1082)] [])
theorem t66615_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,0,9,3,5,2] [] [] t66615 = true := by
  decide +kernel
def t66614 : CertTree := (.advance 8 11 t104478)
theorem t66614_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,9,0,3,5,2] [] [] t66614 = true := by
  dsimp only [t66614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104478_ok]
  decide +kernel
def t66613 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t66613_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,0,0,3,5,2] [] [] t66613 = true := by
  decide +kernel
def t66612 : CertTree := (.advance 8 11 t104477)
theorem t66612_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,0,0,3,5,2] [] [] t66612 = true := by
  dsimp only [t66612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104477_ok]
  decide +kernel
def t66611 : CertTree := (.conflictDup 0 2 8 11)
theorem t66611_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,0,0,3,5,2] [] [] t66611 = true := by
  decide +kernel
def t66610 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t66610_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,0,0,3,5,2] [9] [] t66610 = true := by
  decide +kernel
def t66609 : CertTree := (.conflictDup 5 7 9 11)
theorem t66609_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,5,0,3,9,2] [] [] t66609 = true := by
  decide +kernel
def t66608 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t66608_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,5,9,3,0,2] [] [] t66608 = true := by
  decide +kernel
def t66607 : CertTree := (.branch false t104473 [(2,t104474),(7,t104475),(9,t104476)])
theorem t66607_ok : checkTreeNode 12 85 10 [1,7,0,4,9,6,5,0,3,0,2] [] [] t66607 = true := by
  dsimp only [t66607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104473_ok,t104474_ok,t104475_ok,t104476_ok]
  decide +kernel
def t66606 : CertTree := (.dual 10001 [(625,p 0x2e5a924c941c420c3c72902946),(1563,p 0xb96a49325071a2948),(312,p 0xb96a49121071a2948)] [])
theorem t66606_ok : checkTreeNode 12 85 10 [1,7,9,4,0,6,5,0,3,0,2] [] [] t66606 = true := by
  decide +kernel
def t66605 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66605_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,5,0,3,0,2] [9] [] t66605 = true := by
  decide +kernel
def t66604 : CertTree := (.advance 3 5 t104472)
theorem t66604_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,5,0,3,9,2] [] [] t66604 = true := by
  dsimp only [t66604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104472_ok]
  decide +kernel
def t66603 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66603_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,5,9,3,0,2] [] [] t66603 = true := by
  decide +kernel
def t66602 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2),(3462,p 0x5294)] [])
theorem t66602_ok : checkTreeNode 12 85 10 [1,7,0,4,6,9,5,0,3,0,2] [] [] t66602 = true := by
  decide +kernel
def t66601 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66601_ok : checkTreeNode 12 85 10 [1,7,9,4,6,0,5,0,3,0,2] [] [] t66601 = true := by
  decide +kernel
def t66600 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66600_ok : checkTreeNode 12 85 10 [1,7,0,4,6,0,5,0,3,0,2] [9] [] t66600 = true := by
  decide +kernel
def t66599 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66599_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,5,9,3,8,2] [] [] t66599 = true := by
  decide +kernel
def t66598 : CertTree := (.advance 9 11 t104471)
theorem t66598_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,5,0,3,8,2] [] [] t66598 = true := by
  dsimp only [t66598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104471_ok]
  decide +kernel
def t66597 : CertTree := (.conflictDup 3 5 8 11)
theorem t66597_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,5,0,3,8,2] [] [] t66597 = true := by
  decide +kernel
def t66596 : CertTree := (.conflictDup 2 4 8 11)
theorem t66596_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,5,0,3,8,2] [] [] t66596 = true := by
  decide +kernel
def t66595 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t66595_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,5,0,3,8,2] [9] [] t66595 = true := by
  decide +kernel
def t66594 : CertTree := (.branch false t104467 [(2,t104468),(4,t104469),(7,t104470)])
theorem t66594_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,5,0,3,9,2] [] [] t66594 = true := by
  dsimp only [t66594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104467_ok,t104468_ok,t104469_ok,t104470_ok]
  decide +kernel
def t66593 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66593_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,5,9,3,0,2] [] [] t66593 = true := by
  decide +kernel
def t66592 : CertTree := (.conflictDup 3 5 5 7)
theorem t66592_ok : checkTreeNode 12 85 10 [1,6,0,4,9,8,5,0,3,0,2] [] [] t66592 = true := by
  decide +kernel
def t66591 : CertTree := (.conflictDup 2 4 5 7)
theorem t66591_ok : checkTreeNode 12 85 10 [1,6,9,4,0,8,5,0,3,0,2] [] [] t66591 = true := by
  decide +kernel
def t66590 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66590_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,5,0,3,0,2] [9] [] t66590 = true := by
  decide +kernel
def t66589 : CertTree := (.conflictDup 3 5 8 10)
theorem t66589_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,5,0,3,9,2] [] [] t66589 = true := by
  decide +kernel
def t66588 : CertTree := (.conflictDup 3 5 7 9)
theorem t66588_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,5,9,3,0,2] [] [] t66588 = true := by
  decide +kernel
def t66587 : CertTree := (.branch false t104463 [(2,t104464),(7,t104465),(9,t104466)])
theorem t66587_ok : checkTreeNode 12 85 10 [1,6,0,4,8,9,5,0,3,0,2] [] [] t66587 = true := by
  dsimp only [t66587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104463_ok,t104464_ok,t104465_ok,t104466_ok]
  decide +kernel
def t66586 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66586_ok : checkTreeNode 12 85 10 [1,6,9,4,8,0,5,0,3,0,2] [] [] t66586 = true := by
  decide +kernel
def t66585 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66585_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,5,0,3,0,2] [9] [] t66585 = true := by
  decide +kernel
def t35807 : CertTree := (.branch false t66610 [(1,t66611),(2,t66612),(4,t66613),(6,t66614),(7,t66615)])
theorem t35807_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,0,3,5,2] [] [] t35807 = true := by
  dsimp only [t35807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66610_ok,t66611_ok,t66612_ok,t66613_ok,t66614_ok,t66615_ok]
  decide +kernel
def t35806 : CertTree := (.branch false t66605 [(2,t66606),(4,t66607),(7,t66608),(9,t66609)])
theorem t35806_ok : checkTreeNode 12 85 9 [1,7,0,4,0,6,5,0,3,0,2] [] [] t35806 = true := by
  dsimp only [t35806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66605_ok,t66606_ok,t66607_ok,t66608_ok,t66609_ok]
  decide +kernel
def t35805 : CertTree := (.branch false t66600 [(2,t66601),(5,t66602),(7,t66603),(9,t66604)])
theorem t35805_ok : checkTreeNode 12 85 9 [1,7,0,4,6,0,5,0,3,0,2] [] [] t35805 = true := by
  dsimp only [t35805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66600_ok,t66601_ok,t66602_ok,t66603_ok,t66604_ok]
  decide +kernel
def t35804 : CertTree := (.conflictDup 2 4 9 11)
theorem t35804_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,5,0,3,8,2] [] [] t35804 = true := by
  decide +kernel
def t35803 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394818a3162882),(1,p 0x2e5a922d481e314814a3122082),(2,p 0x172d4916a40f18a4122082),(3,p 0xb96a48d14a40e1882),(1,p 0x5a9414a50a1082)] [])
theorem t35803_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,5,8,3,0,2] [] [] t35803 = true := by
  decide +kernel
def t35802 : CertTree := (.conflictDup 3 5 5 7)
theorem t35802_ok : checkTreeNode 12 85 9 [1,0,6,4,8,7,5,0,3,0,2] [] [] t35802 = true := by
  decide +kernel
def t35801 : CertTree := (.dual 10000 [(476,p 0x172d492a4a0e25061e3148),(476,p 0x172d49264a0e21061a3148),(1429,p 0xb96a49321071a3148)] [])
theorem t35801_ok : checkTreeNode 12 85 9 [1,8,6,4,0,7,5,0,3,0,2] [] [] t35801 = true := by
  decide +kernel
def t35800 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t35800_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,5,0,3,0,2] [8] [] t35800 = true := by
  decide +kernel
def t35799 : CertTree := (.branch false t66595 [(2,t66596),(4,t66597),(5,t66598),(7,t66599)])
theorem t35799_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,5,0,3,8,2] [] [] t35799 = true := by
  dsimp only [t35799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66595_ok,t66596_ok,t66597_ok,t66598_ok,t66599_ok]
  decide +kernel
def t35798 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cba6414834518828c2),(131,p 0x172d4916a40b51c9a6394834518828c2),(307,p 0x172d4916a40b51c9a2394834518828c2),(88,p 0x172d4916a40b51c9a239482c418820c2),(132,p 0x172d4916a40b51c9a231482c418820c2),(350,p 0x172d4916a40b51c89e29482c418820c2),(132,p 0x172d4916a40b51c89e294824318818c2)] [])
theorem t35798_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,5,8,3,0,2] [] [] t35798 = true := by
  decide +kernel
def t35797 : CertTree := (.branch false t66590 [(2,t66591),(4,t66592),(7,t66593),(9,t66594)])
theorem t35797_ok : checkTreeNode 12 85 9 [1,6,0,4,0,8,5,0,3,0,2] [] [] t35797 = true := by
  dsimp only [t35797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66590_ok,t66591_ok,t66592_ok,t66593_ok,t66594_ok]
  decide +kernel
def t35796 : CertTree := (.branch false t66585 [(2,t66586),(5,t66587),(7,t66588),(9,t66589)])
theorem t35796_ok : checkTreeNode 12 85 9 [1,6,0,4,8,0,5,0,3,0,2] [] [] t35796 = true := by
  dsimp only [t35796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66585_ok,t66586_ok,t66587_ok,t66588_ok,t66589_ok]
  decide +kernel
def t35795 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35795_ok : checkTreeNode 12 85 9 [1,6,8,4,0,0,5,0,3,0,2] [] [] t35795 = true := by
  decide +kernel
def t35794 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t35794_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,5,0,3,0,2] [8] [] t35794 = true := by
  decide +kernel
def t18127 : CertTree := (.advance 8 10 t35807)
theorem t18127_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,0,3,5,2] [] [] t18127 = true := by
  dsimp only [t18127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35807_ok]
  decide +kernel
def t18126 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t18126_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,5,7,3,6,2] [] [] t18126 = true := by
  decide +kernel
def t18125 : CertTree := (.dual 10 [(1,p 0x5cb41c4a0c3c72906922082),(2,p 0x529438a1082)] [])
theorem t18125_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,5,0,3,6,2] [] [] t18125 = true := by
  decide +kernel
def t18124 : CertTree := (.conflictDup 3 5 8 11)
theorem t18124_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,5,0,3,6,2] [] [] t18124 = true := by
  decide +kernel
def t18123 : CertTree := (.conflictDup 2 4 8 11)
theorem t18123_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,5,0,3,6,2] [] [] t18123 = true := by
  decide +kernel
def t18122 : CertTree := (.conflictDup 0 2 9 11)
theorem t18122_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,5,0,3,6,2] [] [] t18122 = true := by
  decide +kernel
def t18121 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t18121_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,5,0,3,6,2] [7] [] t18121 = true := by
  decide +kernel
def t18120 : CertTree := (.dual 10 [(1,p 0x5cb41c4a0c3c72906922082),(2,p 0x529438a1082)] [])
theorem t18120_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,5,0,3,7,2] [] [] t18120 = true := by
  decide +kernel
def t18119 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t18119_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,5,7,3,0,2] [] [] t18119 = true := by
  decide +kernel
def t18118 : CertTree := (.conflictDup 3 5 5 7)
theorem t18118_ok : checkTreeNode 12 85 8 [1,0,0,4,7,6,5,0,3,0,2] [] [] t18118 = true := by
  decide +kernel
def t18117 : CertTree := (.conflictDup 2 4 5 7)
theorem t18117_ok : checkTreeNode 12 85 8 [1,0,7,4,0,6,5,0,3,0,2] [] [] t18117 = true := by
  decide +kernel
def t18116 : CertTree := (.advance 0 2 t35806)
theorem t18116_ok : checkTreeNode 12 85 8 [1,7,0,4,0,6,5,0,3,0,2] [] [] t18116 = true := by
  dsimp only [t18116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35806_ok]
  decide +kernel
def t18115 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t18115_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,5,0,3,0,2] [7] [] t18115 = true := by
  decide +kernel
def t18114 : CertTree := (.conflictDup 3 5 8 10)
theorem t18114_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,5,0,3,7,2] [] [] t18114 = true := by
  decide +kernel
def t18113 : CertTree := (.conflictDup 3 5 7 9)
theorem t18113_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,5,7,3,0,2] [] [] t18113 = true := by
  decide +kernel
def t18112 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t18112_ok : checkTreeNode 12 85 8 [1,0,0,4,6,7,5,0,3,0,2] [] [] t18112 = true := by
  decide +kernel
def t18111 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18111_ok : checkTreeNode 12 85 8 [1,0,7,4,6,0,5,0,3,0,2] [] [] t18111 = true := by
  decide +kernel
def t18110 : CertTree := (.advance 0 2 t35805)
theorem t18110_ok : checkTreeNode 12 85 8 [1,7,0,4,6,0,5,0,3,0,2] [] [] t18110 = true := by
  dsimp only [t18110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35805_ok]
  decide +kernel
def t18109 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t18109_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,5,0,3,0,2] [7] [] t18109 = true := by
  decide +kernel
def t18108 : CertTree := (.conflictDup 2 4 8 10)
theorem t18108_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,5,0,3,7,2] [] [] t18108 = true := by
  decide +kernel
def t18107 : CertTree := (.conflictDup 2 4 7 9)
theorem t18107_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,5,7,3,0,2] [] [] t18107 = true := by
  decide +kernel
def t18106 : CertTree := (.branch false t35800 [(1,t35801),(4,t35802),(7,t35803),(9,t35804)])
theorem t18106_ok : checkTreeNode 12 85 8 [1,0,6,4,0,7,5,0,3,0,2] [] [] t18106 = true := by
  dsimp only [t18106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35800_ok,t35801_ok,t35802_ok,t35803_ok,t35804_ok]
  decide +kernel
def t18105 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18105_ok : checkTreeNode 12 85 8 [1,0,6,4,7,0,5,0,3,0,2] [] [] t18105 = true := by
  decide +kernel
def t18104 : CertTree := (.dual 10002 [(556,p 0x172d492e4a0e4cf18a40c51852882942),(1111,p 0x2e5a924c941c79a2948),(555,p 0x2e5a9244841c79a2948)] [])
theorem t18104_ok : checkTreeNode 12 85 8 [1,7,6,4,0,0,5,0,3,0,2] [] [] t18104 = true := by
  decide +kernel
def t18103 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t18103_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,5,0,3,0,2] [7] [] t18103 = true := by
  decide +kernel
def t18102 : CertTree := (.branch false t35794 [(2,t35795),(4,t35796),(5,t35797),(7,t35798),(9,t35799)])
theorem t18102_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,5,0,3,0,2] [] [] t18102 = true := by
  dsimp only [t18102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35794_ok,t35795_ok,t35796_ok,t35797_ok,t35798_ok,t35799_ok]
  decide +kernel
def t8481 : CertTree := (.dual 10004 [(152,p 0x5d34472906922082),(1212,p 0x4d13c62905922082),(151,p 0x44d34629048a1082),(758,p 0x3cd14a50a1082)] [])
theorem t8481_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,6,3,5,2] [] [] t8481 = true := by
  decide +kernel
def t8480 : CertTree := (.dual 10 [(1,p 0xb9683913c72905922082),(1,p 0x10840f2c529048a1082),(1,p 0x34529438a1082)] [])
theorem t8480_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,6,0,3,5,2] [] [] t8480 = true := by
  decide +kernel
def t8479 : CertTree := (.advance 9 11 t18127)
theorem t8479_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,0,0,3,5,2] [] [] t8479 = true := by
  dsimp only [t8479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18127_ok]
  decide +kernel
def t8478 : CertTree := (.conflictDup 3 5 8 11)
theorem t8478_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,0,0,3,5,2] [] [] t8478 = true := by
  decide +kernel
def t8477 : CertTree := (.conflictDup 2 4 8 11)
theorem t8477_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,0,0,3,5,2] [] [] t8477 = true := by
  decide +kernel
def t8476 : CertTree := (.conflictDup 0 2 9 11)
theorem t8476_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,0,0,3,5,2] [] [] t8476 = true := by
  decide +kernel
def t8475 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t8475_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,0,3,5,2] [6] [] t8475 = true := by
  decide +kernel
def t8474 : CertTree := (.branch false t18121 [(1,t18122),(2,t18123),(4,t18124),(5,t18125),(7,t18126)])
theorem t8474_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,0,3,6,2] [] [] t8474 = true := by
  dsimp only [t8474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18121_ok,t18122_ok,t18123_ok,t18124_ok,t18125_ok,t18126_ok]
  decide +kernel
def t8473 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t8473_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,6,3,0,2] [] [] t8473 = true := by
  decide +kernel
def t8472 : CertTree := (.branch false t18115 [(1,t18116),(2,t18117),(4,t18118),(7,t18119),(9,t18120)])
theorem t8472_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,5,0,3,0,2] [] [] t8472 = true := by
  dsimp only [t8472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18115_ok,t18116_ok,t18117_ok,t18118_ok,t18119_ok,t18120_ok]
  decide +kernel
def t8471 : CertTree := (.branch false t18109 [(1,t18110),(2,t18111),(5,t18112),(7,t18113),(9,t18114)])
theorem t8471_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,5,0,3,0,2] [] [] t8471 = true := by
  dsimp only [t8471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18109_ok,t18110_ok,t18111_ok,t18112_ok,t18113_ok,t18114_ok]
  decide +kernel
def t8470 : CertTree := (.branch false t18103 [(1,t18104),(4,t18105),(5,t18106),(7,t18107),(9,t18108)])
theorem t8470_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,5,0,3,0,2] [] [] t8470 = true := by
  dsimp only [t8470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18103_ok,t18104_ok,t18105_ok,t18106_ok,t18107_ok,t18108_ok]
  decide +kernel
def t8469 : CertTree := (.advance 0 2 t18102)
theorem t8469_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,5,0,3,0,2] [] [] t8469 = true := by
  dsimp only [t8469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18102_ok]
  decide +kernel
def t8468 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t8468_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,0,3,0,2] [6] [] t8468 = true := by
  decide +kernel
def t3198 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3198_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,0,3,0,2] [5] [] t3198 = true := by
  decide +kernel
def t3197 : CertTree := (.branch false t8475 [(1,t8476),(2,t8477),(4,t8478),(5,t8479),(6,t8480),(7,t8481)])
theorem t3197_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,0,3,5,2] [] [] t3197 = true := by
  dsimp only [t3197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8475_ok,t8476_ok,t8477_ok,t8478_ok,t8479_ok,t8480_ok,t8481_ok]
  decide +kernel
def t3196 : CertTree := (.dual 10001 [(229,p 0x5cb5245a905d34c82906962882),(321,p 0x5cb5245a905533c62905922082),(505,p 0x5cb5245a904d13462905922082),(482,p 0x5cb5245a904cf34629048e1882),(550,p 0xd14a50a1082),(92,p 0x14a50a1082)] [])
theorem t3196_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,5,3,0,2] [] [] t3196 = true := by
  decide +kernel
def t3195 : CertTree := (.branch false t8468 [(1,t8469),(2,t8470),(4,t8471),(5,t8472),(7,t8473),(9,t8474)])
theorem t3195_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,5,0,3,0,2] [] [] t3195 = true := by
  dsimp only [t3195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8468_ok,t8469_ok,t8470_ok,t8471_ok,t8472_ok,t8473_ok,t8474_ok]
  decide +kernel
end Pure12L85
