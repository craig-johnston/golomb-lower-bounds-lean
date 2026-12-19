import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207102 : CertTree := (.conflictDup 1 3 8 11)
theorem t207102_ok : checkTreeNode 12 85 15 [2,1,14,7,9,13,8,12,5,6,4] [] [] t207102 = true := by
  decide +kernel
def t207101 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207101_ok : checkTreeNode 12 85 15 [2,1,0,7,9,13,8,12,5,6,4] [14] [] t207101 = true := by
  decide +kernel
def t198950 : CertTree := (.conflictDup 4 6 6 8)
theorem t198950_ok : checkTreeNode 12 85 14 [2,1,0,9,8,12,7,13,5,6,4] [] [] t198950 = true := by
  decide +kernel
def t198949 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t198949_ok : checkTreeNode 12 85 14 [2,1,13,9,8,12,7,0,5,6,4] [] [] t198949 = true := by
  decide +kernel
def t198948 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198948_ok : checkTreeNode 12 85 14 [2,1,0,9,8,12,7,0,5,6,4] [13] [] t198948 = true := by
  decide +kernel
def t198947 : CertTree := (.conflictDup 4 7 7 11)
theorem t198947_ok : checkTreeNode 12 85 14 [2,1,0,8,12,9,7,13,5,6,4] [] [] t198947 = true := by
  decide +kernel
def t198946 : CertTree := (.conflictDup 0 3 5 7)
theorem t198946_ok : checkTreeNode 12 85 14 [2,1,13,8,12,9,7,0,5,6,4] [] [] t198946 = true := by
  decide +kernel
def t198945 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198945_ok : checkTreeNode 12 85 14 [2,1,0,8,12,9,7,0,5,6,4] [13] [] t198945 = true := by
  decide +kernel
def t198944 : CertTree := (.conflictDup 4 7 7 11)
theorem t198944_ok : checkTreeNode 12 85 14 [2,1,0,8,9,12,7,13,5,6,4] [] [] t198944 = true := by
  decide +kernel
def t198943 : CertTree := (.conflictDup 2 4 4 6)
theorem t198943_ok : checkTreeNode 12 85 14 [2,1,13,8,9,12,7,0,5,6,4] [] [] t198943 = true := by
  decide +kernel
def t198942 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198942_ok : checkTreeNode 12 85 14 [2,1,0,8,9,12,7,0,5,6,4] [13] [] t198942 = true := by
  decide +kernel
def t198941 : CertTree := (.conflictDup 3 5 6 8)
theorem t198941_ok : checkTreeNode 12 85 14 [2,1,0,8,13,7,9,12,5,6,4] [] [] t198941 = true := by
  decide +kernel
def t198940 : CertTree := (.conflictDup 2 4 6 8)
theorem t198940_ok : checkTreeNode 12 85 14 [2,1,13,8,0,7,9,12,5,6,4] [] [] t198940 = true := by
  decide +kernel
def t198939 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198939_ok : checkTreeNode 12 85 14 [2,1,0,8,0,7,9,12,5,6,4] [13] [] t198939 = true := by
  decide +kernel
def t198938 : CertTree := (.conflictDup 4 7 7 11)
theorem t198938_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,9,13,5,6,4] [] [] t198938 = true := by
  decide +kernel
def t198937 : CertTree := (.conflictDup 0 3 5 7)
theorem t198937_ok : checkTreeNode 12 85 14 [2,1,13,8,12,7,9,0,5,6,4] [] [] t198937 = true := by
  decide +kernel
def t198936 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198936_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,9,0,5,6,4] [13] [] t198936 = true := by
  decide +kernel
def t198935 : CertTree := (.conflictDup 4 7 7 11)
theorem t198935_ok : checkTreeNode 12 85 14 [2,1,0,8,9,7,12,13,5,6,4] [] [] t198935 = true := by
  decide +kernel
def t198934 : CertTree := (.conflictDup 0 3 4 6)
theorem t198934_ok : checkTreeNode 12 85 14 [2,1,13,8,9,7,12,0,5,6,4] [] [] t198934 = true := by
  decide +kernel
def t198933 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198933_ok : checkTreeNode 12 85 14 [2,1,0,8,9,7,12,0,5,6,4] [13] [] t198933 = true := by
  decide +kernel
def t198932 : CertTree := (.conflictDup 4 6 6 8)
theorem t198932_ok : checkTreeNode 12 85 14 [2,1,0,9,7,13,8,12,5,6,4] [] [] t198932 = true := by
  decide +kernel
def t198931 : CertTree := (.conflictDup 1 4 7 10)
theorem t198931_ok : checkTreeNode 12 85 14 [2,1,13,9,7,0,8,12,5,6,4] [] [] t198931 = true := by
  decide +kernel
def t198930 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198930_ok : checkTreeNode 12 85 14 [2,1,0,9,7,0,8,12,5,6,4] [13] [] t198930 = true := by
  decide +kernel
def t198929 : CertTree := (.conflictDup 3 6 7 11)
theorem t198929_ok : checkTreeNode 12 85 14 [2,1,0,9,7,12,8,13,5,6,4] [] [] t198929 = true := by
  decide +kernel
def t198928 : CertTree := (.conflictDup 0 3 3 5)
theorem t198928_ok : checkTreeNode 12 85 14 [2,1,13,9,7,12,8,0,5,6,4] [] [] t198928 = true := by
  decide +kernel
def t198927 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198927_ok : checkTreeNode 12 85 14 [2,1,0,9,7,12,8,0,5,6,4] [13] [] t198927 = true := by
  decide +kernel
def t198926 : CertTree := (.conflictDup 3 6 7 11)
theorem t198926_ok : checkTreeNode 12 85 14 [2,1,0,7,12,9,8,13,5,6,4] [] [] t198926 = true := by
  decide +kernel
def t198925 : CertTree := (.conflictDup 1 4 4 6)
theorem t198925_ok : checkTreeNode 12 85 14 [2,1,13,7,12,9,8,0,5,6,4] [] [] t198925 = true := by
  decide +kernel
def t198924 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198924_ok : checkTreeNode 12 85 14 [2,1,0,7,12,9,8,0,5,6,4] [13] [] t198924 = true := by
  decide +kernel
def t198923 : CertTree := (.branch false t207101 [(2,t207102)])
theorem t198923_ok : checkTreeNode 12 85 14 [2,1,0,7,9,13,8,12,5,6,4] [] [] t198923 = true := by
  dsimp only [t198923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207101_ok,t207102_ok]
  decide +kernel
def t198922 : CertTree := (.conflictDup 0 4 7 10)
theorem t198922_ok : checkTreeNode 12 85 14 [2,1,13,7,9,0,8,12,5,6,4] [] [] t198922 = true := by
  decide +kernel
def t198921 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198921_ok : checkTreeNode 12 85 14 [2,1,0,7,9,0,8,12,5,6,4] [13] [] t198921 = true := by
  decide +kernel
def t198920 : CertTree := (.conflictDup 3 6 7 11)
theorem t198920_ok : checkTreeNode 12 85 14 [2,1,0,7,9,12,8,13,5,6,4] [] [] t198920 = true := by
  decide +kernel
def t198919 : CertTree := (.conflictDup 2 4 5 7)
theorem t198919_ok : checkTreeNode 12 85 14 [2,1,13,7,9,12,8,0,5,6,4] [] [] t198919 = true := by
  decide +kernel
def t198918 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198918_ok : checkTreeNode 12 85 14 [2,1,0,7,9,12,8,0,5,6,4] [13] [] t198918 = true := by
  decide +kernel
def t198917 : CertTree := (.conflictDup 3 6 6 9)
theorem t198917_ok : checkTreeNode 12 85 14 [2,1,0,7,12,8,9,13,5,6,4] [] [] t198917 = true := by
  decide +kernel
def t198916 : CertTree := (.conflictDup 2 4 4 6)
theorem t198916_ok : checkTreeNode 12 85 14 [2,1,13,7,12,8,9,0,5,6,4] [] [] t198916 = true := by
  decide +kernel
def t198915 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198915_ok : checkTreeNode 12 85 14 [2,1,0,7,12,8,9,0,5,6,4] [13] [] t198915 = true := by
  decide +kernel
def t198914 : CertTree := (.conflictDup 3 6 7 10)
theorem t198914_ok : checkTreeNode 12 85 14 [2,1,0,7,9,8,12,13,5,6,4] [] [] t198914 = true := by
  decide +kernel
def t198913 : CertTree := (.conflictDup 2 4 5 7)
theorem t198913_ok : checkTreeNode 12 85 14 [2,1,13,7,9,8,12,0,5,6,4] [] [] t198913 = true := by
  decide +kernel
def t198912 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198912_ok : checkTreeNode 12 85 14 [2,1,0,7,9,8,12,0,5,6,4] [13] [] t198912 = true := by
  decide +kernel
def t180621 : CertTree := (.conflictDup 3 5 7 9)
theorem t180621_ok : checkTreeNode 12 85 13 [2,1,0,9,8,0,7,12,5,6,4] [] [] t180621 = true := by
  decide +kernel
def t180620 : CertTree := (.branch false t198948 [(2,t198949),(7,t198950)])
theorem t180620_ok : checkTreeNode 12 85 13 [2,1,0,9,8,12,7,0,5,6,4] [] [] t180620 = true := by
  dsimp only [t180620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198948_ok,t198949_ok,t198950_ok]
  decide +kernel
def t180619 : CertTree := (.conflictDup 0 3 8 11)
theorem t180619_ok : checkTreeNode 12 85 13 [2,1,12,9,8,0,7,0,5,6,4] [] [] t180619 = true := by
  decide +kernel
def t180618 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180618_ok : checkTreeNode 12 85 13 [2,1,0,9,8,0,7,0,5,6,4] [12] [] t180618 = true := by
  decide +kernel
def t180617 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t180617_ok : checkTreeNode 12 85 13 [2,1,0,8,0,9,7,12,5,6,4] [] [] t180617 = true := by
  decide +kernel
def t180616 : CertTree := (.branch false t198945 [(2,t198946),(7,t198947)])
theorem t180616_ok : checkTreeNode 12 85 13 [2,1,0,8,12,9,7,0,5,6,4] [] [] t180616 = true := by
  dsimp only [t180616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198945_ok,t198946_ok,t198947_ok]
  decide +kernel
def t180615 : CertTree := (.conflictDup 0 3 8 11)
theorem t180615_ok : checkTreeNode 12 85 13 [2,1,12,8,0,9,7,0,5,6,4] [] [] t180615 = true := by
  decide +kernel
def t180614 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180614_ok : checkTreeNode 12 85 13 [2,1,0,8,0,9,7,0,5,6,4] [12] [] t180614 = true := by
  decide +kernel
def t180613 : CertTree := (.conflictDup 3 5 7 9)
theorem t180613_ok : checkTreeNode 12 85 13 [2,1,0,8,9,0,7,12,5,6,4] [] [] t180613 = true := by
  decide +kernel
def t180612 : CertTree := (.branch false t198942 [(2,t198943),(7,t198944)])
theorem t180612_ok : checkTreeNode 12 85 13 [2,1,0,8,9,12,7,0,5,6,4] [] [] t180612 = true := by
  dsimp only [t180612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198942_ok,t198943_ok,t198944_ok]
  decide +kernel
def t180611 : CertTree := (.conflictDup 0 3 8 11)
theorem t180611_ok : checkTreeNode 12 85 13 [2,1,12,8,9,0,7,0,5,6,4] [] [] t180611 = true := by
  decide +kernel
def t180610 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180610_ok : checkTreeNode 12 85 13 [2,1,0,8,9,0,7,0,5,6,4] [12] [] t180610 = true := by
  decide +kernel
def t180609 : CertTree := (.branch false t198939 [(2,t198940),(4,t198941)])
theorem t180609_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,9,12,5,6,4] [] [] t180609 = true := by
  dsimp only [t180609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198939_ok,t198940_ok,t198941_ok]
  decide +kernel
def t180608 : CertTree := (.branch false t198936 [(2,t198937),(7,t198938)])
theorem t180608_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,9,0,5,6,4] [] [] t180608 = true := by
  dsimp only [t180608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198936_ok,t198937_ok,t198938_ok]
  decide +kernel
def t180607 : CertTree := (.conflictDup 0 3 8 11)
theorem t180607_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,9,0,5,6,4] [] [] t180607 = true := by
  decide +kernel
def t180606 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180606_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,9,0,5,6,4] [12] [] t180606 = true := by
  decide +kernel
def t180605 : CertTree := (.conflictDup 3 5 7 9)
theorem t180605_ok : checkTreeNode 12 85 13 [2,1,0,8,9,7,0,12,5,6,4] [] [] t180605 = true := by
  decide +kernel
def t180604 : CertTree := (.branch false t198933 [(2,t198934),(7,t198935)])
theorem t180604_ok : checkTreeNode 12 85 13 [2,1,0,8,9,7,12,0,5,6,4] [] [] t180604 = true := by
  dsimp only [t180604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198933_ok,t198934_ok,t198935_ok]
  decide +kernel
def t180603 : CertTree := (.conflictDup 0 3 8 11)
theorem t180603_ok : checkTreeNode 12 85 13 [2,1,12,8,9,7,0,0,5,6,4] [] [] t180603 = true := by
  decide +kernel
def t180602 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t180602_ok : checkTreeNode 12 85 13 [2,1,0,8,9,7,0,0,5,6,4] [12] [] t180602 = true := by
  decide +kernel
def t180601 : CertTree := (.branch false t198930 [(2,t198931),(5,t198932)])
theorem t180601_ok : checkTreeNode 12 85 13 [2,1,0,9,7,0,8,12,5,6,4] [] [] t180601 = true := by
  dsimp only [t180601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198930_ok,t198931_ok,t198932_ok]
  decide +kernel
def t180600 : CertTree := (.branch false t198927 [(2,t198928),(7,t198929)])
theorem t180600_ok : checkTreeNode 12 85 13 [2,1,0,9,7,12,8,0,5,6,4] [] [] t180600 = true := by
  dsimp only [t180600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198927_ok,t198928_ok,t198929_ok]
  decide +kernel
def t180599 : CertTree := (.conflictDup 0 3 8 11)
theorem t180599_ok : checkTreeNode 12 85 13 [2,1,12,9,7,0,8,0,5,6,4] [] [] t180599 = true := by
  decide +kernel
def t180598 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180598_ok : checkTreeNode 12 85 13 [2,1,0,9,7,0,8,0,5,6,4] [12] [] t180598 = true := by
  decide +kernel
def t180597 : CertTree := (.conflictDup 5 7 7 9)
theorem t180597_ok : checkTreeNode 12 85 13 [2,1,0,7,0,9,8,12,5,6,4] [] [] t180597 = true := by
  decide +kernel
def t180596 : CertTree := (.branch false t198924 [(2,t198925),(7,t198926)])
theorem t180596_ok : checkTreeNode 12 85 13 [2,1,0,7,12,9,8,0,5,6,4] [] [] t180596 = true := by
  dsimp only [t180596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198924_ok,t198925_ok,t198926_ok]
  decide +kernel
def t180595 : CertTree := (.conflictDup 0 3 8 11)
theorem t180595_ok : checkTreeNode 12 85 13 [2,1,12,7,0,9,8,0,5,6,4] [] [] t180595 = true := by
  decide +kernel
def t180594 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180594_ok : checkTreeNode 12 85 13 [2,1,0,7,0,9,8,0,5,6,4] [12] [] t180594 = true := by
  decide +kernel
def t180593 : CertTree := (.branch false t198921 [(2,t198922),(5,t198923)])
theorem t180593_ok : checkTreeNode 12 85 13 [2,1,0,7,9,0,8,12,5,6,4] [] [] t180593 = true := by
  dsimp only [t180593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198921_ok,t198922_ok,t198923_ok]
  decide +kernel
def t180592 : CertTree := (.branch false t198918 [(2,t198919),(7,t198920)])
theorem t180592_ok : checkTreeNode 12 85 13 [2,1,0,7,9,12,8,0,5,6,4] [] [] t180592 = true := by
  dsimp only [t180592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198918_ok,t198919_ok,t198920_ok]
  decide +kernel
def t180591 : CertTree := (.conflictDup 0 3 8 11)
theorem t180591_ok : checkTreeNode 12 85 13 [2,1,12,7,9,0,8,0,5,6,4] [] [] t180591 = true := by
  decide +kernel
def t180590 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180590_ok : checkTreeNode 12 85 13 [2,1,0,7,9,0,8,0,5,6,4] [12] [] t180590 = true := by
  decide +kernel
def t180589 : CertTree := (.conflictDup 5 7 7 9)
theorem t180589_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,9,12,5,6,4] [] [] t180589 = true := by
  decide +kernel
def t180588 : CertTree := (.branch false t198915 [(2,t198916),(7,t198917)])
theorem t180588_ok : checkTreeNode 12 85 13 [2,1,0,7,12,8,9,0,5,6,4] [] [] t180588 = true := by
  dsimp only [t180588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198915_ok,t198916_ok,t198917_ok]
  decide +kernel
def t180587 : CertTree := (.conflictDup 0 3 8 11)
theorem t180587_ok : checkTreeNode 12 85 13 [2,1,12,7,0,8,9,0,5,6,4] [] [] t180587 = true := by
  decide +kernel
def t180586 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180586_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,9,0,5,6,4] [12] [] t180586 = true := by
  decide +kernel
def t180585 : CertTree := (.conflictDup 4 6 7 9)
theorem t180585_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,0,12,5,6,4] [] [] t180585 = true := by
  decide +kernel
def t180584 : CertTree := (.branch false t198912 [(2,t198913),(7,t198914)])
theorem t180584_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,12,0,5,6,4] [] [] t180584 = true := by
  dsimp only [t180584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198912_ok,t198913_ok,t198914_ok]
  decide +kernel
def t180583 : CertTree := (.conflictDup 0 3 8 11)
theorem t180583_ok : checkTreeNode 12 85 13 [2,1,12,7,9,8,0,0,5,6,4] [] [] t180583 = true := by
  decide +kernel
def t180582 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t180582_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,0,0,5,6,4] [12] [] t180582 = true := by
  decide +kernel
def t149221 : CertTree := (.branch false t180618 [(2,t180619),(5,t180620),(7,t180621)])
theorem t149221_ok : checkTreeNode 12 85 12 [2,1,0,9,8,0,7,0,5,6,4] [] [] t149221 = true := by
  dsimp only [t149221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180618_ok,t180619_ok,t180620_ok,t180621_ok]
  decide +kernel
def t149220 : CertTree := (.branch false t180614 [(2,t180615),(4,t180616),(7,t180617)])
theorem t149220_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,7,0,5,6,4] [] [] t149220 = true := by
  dsimp only [t149220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180614_ok,t180615_ok,t180616_ok,t180617_ok]
  decide +kernel
def t149219 : CertTree := (.branch false t180610 [(2,t180611),(5,t180612),(7,t180613)])
theorem t149219_ok : checkTreeNode 12 85 12 [2,1,0,8,9,0,7,0,5,6,4] [] [] t149219 = true := by
  dsimp only [t149219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180610_ok,t180611_ok,t180612_ok,t180613_ok]
  decide +kernel
def t149218 : CertTree := (.branch false t180606 [(2,t180607),(4,t180608),(7,t180609)])
theorem t149218_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,9,0,5,6,4] [] [] t149218 = true := by
  dsimp only [t149218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180606_ok,t180607_ok,t180608_ok,t180609_ok]
  decide +kernel
def t149217 : CertTree := (.branch false t180602 [(2,t180603),(6,t180604),(7,t180605)])
theorem t149217_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,0,0,5,6,4] [] [] t149217 = true := by
  dsimp only [t149217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180602_ok,t180603_ok,t180604_ok,t180605_ok]
  decide +kernel
def t149216 : CertTree := (.branch false t180598 [(2,t180599),(5,t180600),(7,t180601)])
theorem t149216_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,8,0,5,6,4] [] [] t149216 = true := by
  dsimp only [t149216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180598_ok,t180599_ok,t180600_ok,t180601_ok]
  decide +kernel
def t149215 : CertTree := (.branch false t180594 [(2,t180595),(4,t180596),(7,t180597)])
theorem t149215_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,8,0,5,6,4] [] [] t149215 = true := by
  dsimp only [t149215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180594_ok,t180595_ok,t180596_ok,t180597_ok]
  decide +kernel
def t149214 : CertTree := (.branch false t180590 [(2,t180591),(5,t180592),(7,t180593)])
theorem t149214_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,8,0,5,6,4] [] [] t149214 = true := by
  dsimp only [t149214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180590_ok,t180591_ok,t180592_ok,t180593_ok]
  decide +kernel
def t149213 : CertTree := (.branch false t180586 [(2,t180587),(4,t180588),(7,t180589)])
theorem t149213_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,9,0,5,6,4] [] [] t149213 = true := by
  dsimp only [t149213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180586_ok,t180587_ok,t180588_ok,t180589_ok]
  decide +kernel
def t149212 : CertTree := (.branch false t180582 [(2,t180583),(6,t180584),(7,t180585)])
theorem t149212_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,0,0,5,6,4] [] [] t149212 = true := by
  dsimp only [t149212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180582_ok,t180583_ok,t180584_ok,t180585_ok]
  decide +kernel
def t110126 : CertTree := (.advance 8 10 t149221)
theorem t110126_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,7,0,5,6,4] [] [] t110126 = true := by
  dsimp only [t110126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149221_ok]
  decide +kernel
def t110125 : CertTree := (.advance 8 10 t149220)
theorem t110125_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,7,0,5,6,4] [] [] t110125 = true := by
  dsimp only [t110125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149220_ok]
  decide +kernel
def t110124 : CertTree := (.advance 8 10 t149219)
theorem t110124_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,7,0,5,6,4] [] [] t110124 = true := by
  dsimp only [t110124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149219_ok]
  decide +kernel
def t110123 : CertTree := (.advance 8 10 t149218)
theorem t110123_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,9,0,5,6,4] [] [] t110123 = true := by
  dsimp only [t110123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149218_ok]
  decide +kernel
def t110122 : CertTree := (.advance 8 10 t149217)
theorem t110122_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,0,0,5,6,4] [] [] t110122 = true := by
  dsimp only [t110122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149217_ok]
  decide +kernel
def t110121 : CertTree := (.advance 8 10 t149216)
theorem t110121_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,8,0,5,6,4] [] [] t110121 = true := by
  dsimp only [t110121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149216_ok]
  decide +kernel
def t110120 : CertTree := (.advance 8 10 t149215)
theorem t110120_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,8,0,5,6,4] [] [] t110120 = true := by
  dsimp only [t110120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149215_ok]
  decide +kernel
def t110119 : CertTree := (.advance 8 10 t149214)
theorem t110119_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,8,0,5,6,4] [] [] t110119 = true := by
  dsimp only [t110119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149214_ok]
  decide +kernel
def t110118 : CertTree := (.advance 8 10 t149213)
theorem t110118_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,9,0,5,6,4] [] [] t110118 = true := by
  dsimp only [t110118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149213_ok]
  decide +kernel
def t110117 : CertTree := (.advance 8 10 t149212)
theorem t110117_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,0,0,5,6,4] [] [] t110117 = true := by
  dsimp only [t110117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149212_ok]
  decide +kernel
def t72385 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72385_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,9,5,6,4] [] [] t72385 = true := by
  decide +kernel
def t72384 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t72384_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,7,0,5,6,4] [] [] t72384 = true := by
  decide +kernel
def t72383 : CertTree := (.advance 9 11 t110126)
theorem t72383_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,7,0,5,6,4] [] [] t72383 = true := by
  dsimp only [t72383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110126_ok]
  decide +kernel
def t72382 : CertTree := (.conflictDup 1 3 9 11)
theorem t72382_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,7,0,5,6,4] [] [] t72382 = true := by
  decide +kernel
def t72381 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72381_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,0,5,6,4] [9] [] t72381 = true := by
  decide +kernel
def t72380 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72380_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,9,5,6,4] [] [] t72380 = true := by
  decide +kernel
def t72379 : CertTree := (.advance 9 11 t110125)
theorem t72379_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,7,0,5,6,4] [] [] t72379 = true := by
  dsimp only [t72379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110125_ok]
  decide +kernel
def t72378 : CertTree := (.advance 9 11 t110124)
theorem t72378_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,7,0,5,6,4] [] [] t72378 = true := by
  dsimp only [t72378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110124_ok]
  decide +kernel
def t72377 : CertTree := (.conflictDup 1 3 9 11)
theorem t72377_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,7,0,5,6,4] [] [] t72377 = true := by
  decide +kernel
def t72376 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72376_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,0,5,6,4] [9] [] t72376 = true := by
  decide +kernel
def t72375 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t72375_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,9,5,6,4] [] [] t72375 = true := by
  decide +kernel
def t72374 : CertTree := (.advance 9 11 t110123)
theorem t72374_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,9,0,5,6,4] [] [] t72374 = true := by
  dsimp only [t72374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110123_ok]
  decide +kernel
def t72373 : CertTree := (.advance 9 11 t110122)
theorem t72373_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,0,0,5,6,4] [] [] t72373 = true := by
  dsimp only [t72373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110122_ok]
  decide +kernel
def t72372 : CertTree := (.conflictDup 1 3 9 11)
theorem t72372_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,0,0,5,6,4] [] [] t72372 = true := by
  decide +kernel
def t72371 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72371_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,0,5,6,4] [9] [] t72371 = true := by
  decide +kernel
def t72370 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72370_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,9,5,6,4] [] [] t72370 = true := by
  decide +kernel
def t72369 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t72369_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,8,0,5,6,4] [] [] t72369 = true := by
  decide +kernel
def t72368 : CertTree := (.advance 9 11 t110121)
theorem t72368_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,8,0,5,6,4] [] [] t72368 = true := by
  dsimp only [t72368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110121_ok]
  decide +kernel
def t72367 : CertTree := (.conflictDup 1 3 9 11)
theorem t72367_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,8,0,5,6,4] [] [] t72367 = true := by
  decide +kernel
def t72366 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72366_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,0,5,6,4] [9] [] t72366 = true := by
  decide +kernel
def t72365 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72365_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,9,5,6,4] [] [] t72365 = true := by
  decide +kernel
def t72364 : CertTree := (.advance 9 11 t110120)
theorem t72364_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,8,0,5,6,4] [] [] t72364 = true := by
  dsimp only [t72364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110120_ok]
  decide +kernel
def t72363 : CertTree := (.advance 9 11 t110119)
theorem t72363_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,8,0,5,6,4] [] [] t72363 = true := by
  dsimp only [t72363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110119_ok]
  decide +kernel
def t72362 : CertTree := (.conflictDup 1 3 9 11)
theorem t72362_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,8,0,5,6,4] [] [] t72362 = true := by
  decide +kernel
def t72361 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72361_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,0,5,6,4] [9] [] t72361 = true := by
  decide +kernel
def t72360 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t72360_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,9,5,6,4] [] [] t72360 = true := by
  decide +kernel
def t72359 : CertTree := (.advance 9 11 t110118)
theorem t72359_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,9,0,5,6,4] [] [] t72359 = true := by
  dsimp only [t72359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110118_ok]
  decide +kernel
def t72358 : CertTree := (.advance 9 11 t110117)
theorem t72358_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,0,0,5,6,4] [] [] t72358 = true := by
  dsimp only [t72358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110117_ok]
  decide +kernel
def t72357 : CertTree := (.conflictDup 1 3 9 11)
theorem t72357_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,0,0,5,6,4] [] [] t72357 = true := by
  decide +kernel
def t72356 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72356_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,0,5,6,4] [9] [] t72356 = true := by
  decide +kernel
def t38835 : CertTree := (.conflictDup 6 8 8 11)
theorem t38835_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,8,5,6,4] [] [] t38835 = true := by
  decide +kernel
def t38834 : CertTree := (.conflictDup 5 7 8 11)
theorem t38834_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,0,5,6,4] [] [] t38834 = true := by
  decide +kernel
def t38833 : CertTree := (.branch false t72381 [(2,t72382),(3,t72383),(5,t72384),(7,t72385)])
theorem t38833_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,0,5,6,4] [] [] t38833 = true := by
  dsimp only [t38833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72381_ok,t72382_ok,t72383_ok,t72384_ok,t72385_ok]
  decide +kernel
def t38832 : CertTree := (.branch false t72376 [(2,t72377),(4,t72378),(5,t72379),(7,t72380)])
theorem t38832_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,0,5,6,4] [] [] t38832 = true := by
  dsimp only [t38832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72376_ok,t72377_ok,t72378_ok,t72379_ok,t72380_ok]
  decide +kernel
def t38831 : CertTree := (.conflictDup 0 3 8 10)
theorem t38831_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,0,5,6,4] [] [] t38831 = true := by
  decide +kernel
def t38830 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t38830_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,0,5,6,4] [8] [] t38830 = true := by
  decide +kernel
def t38829 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t38829_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,8,5,6,4] [] [] t38829 = true := by
  decide +kernel
def t38828 : CertTree := (.conflictDup 5 7 8 11)
theorem t38828_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,0,5,6,4] [] [] t38828 = true := by
  decide +kernel
def t38827 : CertTree := (.conflictDup 4 6 8 11)
theorem t38827_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,0,5,6,4] [] [] t38827 = true := by
  decide +kernel
def t38826 : CertTree := (.branch false t72371 [(2,t72372),(4,t72373),(6,t72374),(7,t72375)])
theorem t38826_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,0,5,6,4] [] [] t38826 = true := by
  dsimp only [t38826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72371_ok,t72372_ok,t72373_ok,t72374_ok,t72375_ok]
  decide +kernel
def t38825 : CertTree := (.conflictDup 0 3 8 10)
theorem t38825_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,0,5,6,4] [] [] t38825 = true := by
  decide +kernel
def t38824 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t38824_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,0,5,6,4] [8] [] t38824 = true := by
  decide +kernel
def t38823 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t38823_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,8,5,6,4] [] [] t38823 = true := by
  decide +kernel
def t38822 : CertTree := (.branch false t72366 [(2,t72367),(3,t72368),(5,t72369),(7,t72370)])
theorem t38822_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,0,5,6,4] [] [] t38822 = true := by
  dsimp only [t38822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72366_ok,t72367_ok,t72368_ok,t72369_ok,t72370_ok]
  decide +kernel
def t38821 : CertTree := (.conflictDup 4 6 8 11)
theorem t38821_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,0,5,6,4] [] [] t38821 = true := by
  decide +kernel
def t38820 : CertTree := (.conflictDup 3 5 8 11)
theorem t38820_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,0,5,6,4] [] [] t38820 = true := by
  decide +kernel
def t38819 : CertTree := (.conflictDup 0 3 8 10)
theorem t38819_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,0,5,6,4] [] [] t38819 = true := by
  decide +kernel
def t38818 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t38818_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,0,5,6,4] [8] [] t38818 = true := by
  decide +kernel
def t38817 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t38817_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,8,5,6,4] [] [] t38817 = true := by
  decide +kernel
def t38816 : CertTree := (.branch false t72361 [(2,t72362),(4,t72363),(5,t72364),(7,t72365)])
theorem t38816_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,0,5,6,4] [] [] t38816 = true := by
  dsimp only [t38816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72361_ok,t72362_ok,t72363_ok,t72364_ok,t72365_ok]
  decide +kernel
def t38815 : CertTree := (.branch false t72356 [(2,t72357),(4,t72358),(6,t72359),(7,t72360)])
theorem t38815_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,0,5,6,4] [] [] t38815 = true := by
  dsimp only [t38815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72356_ok,t72357_ok,t72358_ok,t72359_ok,t72360_ok]
  decide +kernel
def t38814 : CertTree := (.conflictDup 3 5 8 11)
theorem t38814_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,0,5,6,4] [] [] t38814 = true := by
  decide +kernel
def t38813 : CertTree := (.conflictDup 2 4 8 11)
theorem t38813_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,0,5,6,4] [] [] t38813 = true := by
  decide +kernel
def t38812 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t38812_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,0,5,6,4] [8] [] t38812 = true := by
  decide +kernel
def t19294 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19294_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,7,5,6,4] [] [] t19294 = true := by
  decide +kernel
def t19293 : CertTree := (.branch false t38830 [(2,t38831),(3,t38832),(4,t38833),(5,t38834),(7,t38835)])
theorem t19293_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,0,5,6,4] [] [] t19293 = true := by
  dsimp only [t19293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38830_ok,t38831_ok,t38832_ok,t38833_ok,t38834_ok,t38835_ok]
  decide +kernel
def t19292 : CertTree := (.branch false t38824 [(2,t38825),(3,t38826),(4,t38827),(6,t38828),(7,t38829)])
theorem t19292_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,0,5,6,4] [] [] t19292 = true := by
  dsimp only [t19292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38824_ok,t38825_ok,t38826_ok,t38827_ok,t38828_ok,t38829_ok]
  decide +kernel
def t19291 : CertTree := (.branch false t38818 [(2,t38819),(3,t38820),(5,t38821),(6,t38822),(7,t38823)])
theorem t19291_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,0,5,6,4] [] [] t19291 = true := by
  dsimp only [t19291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38818_ok,t38819_ok,t38820_ok,t38821_ok,t38822_ok,t38823_ok]
  decide +kernel
def t19290 : CertTree := (.branch false t38812 [(2,t38813),(4,t38814),(5,t38815),(6,t38816),(7,t38817)])
theorem t19290_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,0,5,6,4] [] [] t19290 = true := by
  dsimp only [t19290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38812_ok,t38813_ok,t38814_ok,t38815_ok,t38816_ok,t38817_ok]
  decide +kernel
def t19289 : CertTree := (.conflictDup 0 3 9 11)
theorem t19289_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,0,5,6,4] [] [] t19289 = true := by
  decide +kernel
def t19288 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t19288_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,0,5,6,4] [7] [] t19288 = true := by
  decide +kernel
def t8893 : CertTree := (.conflictDup 0 3 9 11)
theorem t8893_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,0,0,5,4] [] [] t8893 = true := by
  decide +kernel
def t8892 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t8892_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,0,5,4] [6] [] t8892 = true := by
  decide +kernel
def t8891 : CertTree := (.branch false t19288 [(2,t19289),(3,t19290),(4,t19291),(5,t19292),(6,t19293),(7,t19294)])
theorem t8891_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,5,6,4] [] [] t8891 = true := by
  dsimp only [t8891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19288_ok,t19289_ok,t19290_ok,t19291_ok,t19292_ok,t19293_ok,t19294_ok]
  decide +kernel
end Pure12L85
