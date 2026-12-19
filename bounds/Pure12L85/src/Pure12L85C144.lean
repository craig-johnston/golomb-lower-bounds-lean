import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186621 : CertTree := (.conflictDup 3 7 7 11)
theorem t186621_ok : checkTreeNode 12 85 14 [1,2,0,8,9,10,4,13,7,5,6] [] [] t186621 = true := by
  decide +kernel
def t186620 : CertTree := (.conflictDup 1 4 4 7)
theorem t186620_ok : checkTreeNode 12 85 14 [1,2,13,8,9,10,4,0,7,5,6] [] [] t186620 = true := by
  decide +kernel
def t186619 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186619_ok : checkTreeNode 12 85 14 [1,2,0,8,9,10,4,0,7,5,6] [13] [] t186619 = true := by
  decide +kernel
def t186618 : CertTree := (.conflictDup 3 5 6 8)
theorem t186618_ok : checkTreeNode 12 85 14 [1,2,0,10,7,8,4,13,9,5,6] [] [] t186618 = true := by
  decide +kernel
def t186617 : CertTree := (.conflictDup 1 3 4 6)
theorem t186617_ok : checkTreeNode 12 85 14 [1,2,13,10,7,8,4,0,9,5,6] [] [] t186617 = true := by
  decide +kernel
def t186616 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186616_ok : checkTreeNode 12 85 14 [1,2,0,10,7,8,4,0,9,5,6] [13] [] t186616 = true := by
  decide +kernel
def t186615 : CertTree := (.conflictDup 4 7 7 9)
theorem t186615_ok : checkTreeNode 12 85 14 [1,2,0,7,10,8,4,13,9,5,6] [] [] t186615 = true := by
  decide +kernel
def t186614 : CertTree := (.conflictDup 2 4 8 11)
theorem t186614_ok : checkTreeNode 12 85 14 [1,2,13,7,10,8,4,0,9,5,6] [] [] t186614 = true := by
  decide +kernel
def t186613 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186613_ok : checkTreeNode 12 85 14 [1,2,0,7,10,8,4,0,9,5,6] [13] [] t186613 = true := by
  decide +kernel
def t186612 : CertTree := (.conflictDup 3 7 7 11)
theorem t186612_ok : checkTreeNode 12 85 14 [1,2,0,8,9,10,4,13,6,5,7] [] [] t186612 = true := by
  decide +kernel
def t186611 : CertTree := (.conflictDup 1 4 4 7)
theorem t186611_ok : checkTreeNode 12 85 14 [1,2,13,8,9,10,4,0,6,5,7] [] [] t186611 = true := by
  decide +kernel
def t186610 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186610_ok : checkTreeNode 12 85 14 [1,2,0,8,9,10,4,0,6,5,7] [13] [] t186610 = true := by
  decide +kernel
def t157794 : CertTree := (.branch false t186619 [(2,t186620),(7,t186621)])
theorem t157794_ok : checkTreeNode 12 85 13 [1,2,0,8,9,10,4,0,7,5,6] [] [] t157794 = true := by
  dsimp only [t157794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186619_ok,t186620_ok,t186621_ok]
  decide +kernel
def t157793 : CertTree := (.conflictDup 3 5 6 8)
theorem t157793_ok : checkTreeNode 12 85 13 [1,2,0,9,7,10,4,12,8,5,6] [] [] t157793 = true := by
  decide +kernel
def t157792 : CertTree := (.conflictDup 1 3 5 7)
theorem t157792_ok : checkTreeNode 12 85 13 [1,2,12,9,7,10,4,0,8,5,6] [] [] t157792 = true := by
  decide +kernel
def t157791 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157791_ok : checkTreeNode 12 85 13 [1,2,0,9,7,10,4,0,8,5,6] [12] [] t157791 = true := by
  decide +kernel
def t157790 : CertTree := (.branch false t186616 [(2,t186617),(7,t186618)])
theorem t157790_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,4,0,9,5,6] [] [] t157790 = true := by
  dsimp only [t157790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186616_ok,t186617_ok,t186618_ok]
  decide +kernel
def t157789 : CertTree := (.branch false t186613 [(2,t186614),(7,t186615)])
theorem t157789_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,4,0,9,5,6] [] [] t157789 = true := by
  dsimp only [t157789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186613_ok,t186614_ok,t186615_ok]
  decide +kernel
def t157788 : CertTree := (.branch false t186610 [(2,t186611),(7,t186612)])
theorem t157788_ok : checkTreeNode 12 85 13 [1,2,0,8,9,10,4,0,6,5,7] [] [] t157788 = true := by
  dsimp only [t157788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186610_ok,t186611_ok,t186612_ok]
  decide +kernel
def t117926 : CertTree := (.advance 8 10 t157794)
theorem t117926_ok : checkTreeNode 12 85 12 [1,2,0,8,9,10,4,0,7,5,6] [] [] t117926 = true := by
  dsimp only [t117926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157794_ok]
  decide +kernel
def t117925 : CertTree := (.branch false t157791 [(2,t157792),(7,t157793)])
theorem t117925_ok : checkTreeNode 12 85 12 [1,2,0,9,7,10,4,0,8,5,6] [] [] t117925 = true := by
  dsimp only [t117925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157791_ok,t157792_ok,t157793_ok]
  decide +kernel
def t117924 : CertTree := (.advance 5 7 t157790)
theorem t117924_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,4,0,9,5,6] [] [] t117924 = true := by
  dsimp only [t117924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157790_ok]
  decide +kernel
def t117923 : CertTree := (.advance 5 7 t157789)
theorem t117923_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,4,0,9,5,6] [] [] t117923 = true := by
  dsimp only [t117923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157789_ok]
  decide +kernel
def t117922 : CertTree := (.advance 9 11 t157788)
theorem t117922_ok : checkTreeNode 12 85 12 [1,2,0,8,9,10,4,0,6,5,7] [] [] t117922 = true := by
  dsimp only [t117922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157788_ok]
  decide +kernel
def t79980 : CertTree := (.conflictDup 4 6 7 9)
theorem t79980_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,4,10,7,5,6] [] [] t79980 = true := by
  decide +kernel
def t79979 : CertTree := (.conflictDup 3 5 8 11)
theorem t79979_ok : checkTreeNode 12 85 11 [1,2,0,10,8,9,4,0,7,5,6] [] [] t79979 = true := by
  decide +kernel
def t79978 : CertTree := (.conflictDup 1 3 8 10)
theorem t79978_ok : checkTreeNode 12 85 11 [1,2,10,0,8,9,4,0,7,5,6] [] [] t79978 = true := by
  decide +kernel
def t79977 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79977_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,4,0,7,5,6] [10] [] t79977 = true := by
  decide +kernel
def t79976 : CertTree := (.conflictDup 3 5 7 9)
theorem t79976_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,10,7,5,6] [] [] t79976 = true := by
  decide +kernel
def t79975 : CertTree := (.conflictDup 4 6 8 11)
theorem t79975_ok : checkTreeNode 12 85 11 [1,2,0,9,8,10,4,0,7,5,6] [] [] t79975 = true := by
  decide +kernel
def t79974 : CertTree := (.conflictDup 1 3 8 10)
theorem t79974_ok : checkTreeNode 12 85 11 [1,2,10,9,8,0,4,0,7,5,6] [] [] t79974 = true := by
  decide +kernel
def t79973 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79973_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,0,7,5,6] [10] [] t79973 = true := by
  decide +kernel
def t79972 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t79972_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,4,10,7,5,6] [] [] t79972 = true := by
  decide +kernel
def t79971 : CertTree := (.conflictDup 3 5 8 11)
theorem t79971_ok : checkTreeNode 12 85 11 [1,2,0,8,10,9,4,0,7,5,6] [] [] t79971 = true := by
  decide +kernel
def t79970 : CertTree := (.conflictDup 2 4 8 11)
theorem t79970_ok : checkTreeNode 12 85 11 [1,2,10,8,0,9,4,0,7,5,6] [] [] t79970 = true := by
  decide +kernel
def t79969 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79969_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,4,0,7,5,6] [10] [] t79969 = true := by
  decide +kernel
def t79968 : CertTree := (.conflictDup 3 5 7 9)
theorem t79968_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,10,7,5,6] [] [] t79968 = true := by
  decide +kernel
def t79967 : CertTree := (.advance 9 11 t117926)
theorem t79967_ok : checkTreeNode 12 85 11 [1,2,0,8,9,10,4,0,7,5,6] [] [] t79967 = true := by
  dsimp only [t79967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117926_ok]
  decide +kernel
def t79966 : CertTree := (.conflictDup 2 4 8 11)
theorem t79966_ok : checkTreeNode 12 85 11 [1,2,10,8,9,0,4,0,7,5,6] [] [] t79966 = true := by
  decide +kernel
def t79965 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79965_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,0,7,5,6] [10] [] t79965 = true := by
  decide +kernel
def t79964 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79964_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,10,8,5,6] [] [] t79964 = true := by
  decide +kernel
def t79963 : CertTree := (.advance 9 11 t117925)
theorem t79963_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,4,0,8,5,6] [] [] t79963 = true := by
  dsimp only [t79963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117925_ok]
  decide +kernel
def t79962 : CertTree := (.conflictDup 2 4 8 11)
theorem t79962_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,4,0,8,5,6] [] [] t79962 = true := by
  decide +kernel
def t79961 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79961_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,4,0,8,5,6] [10] [] t79961 = true := by
  decide +kernel
def t79960 : CertTree := (.conflictDup 5 8 8 11)
theorem t79960_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,4,8,10,5,6] [] [] t79960 = true := by
  decide +kernel
def t79959 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79959_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,4,8,0,5,6] [] [] t79959 = true := by
  decide +kernel
def t79958 : CertTree := (.conflictDup 1 3 6 8)
theorem t79958_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,4,8,0,5,6] [] [] t79958 = true := by
  decide +kernel
def t79957 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79957_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,4,8,0,5,6] [10] [] t79957 = true := by
  decide +kernel
def t79956 : CertTree := (.conflictDup 6 8 8 10)
theorem t79956_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,4,10,9,5,6] [] [] t79956 = true := by
  decide +kernel
def t79955 : CertTree := (.advance 9 11 t117924)
theorem t79955_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,4,0,9,5,6] [] [] t79955 = true := by
  dsimp only [t79955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117924_ok]
  decide +kernel
def t79954 : CertTree := (.conflictDup 1 3 5 7)
theorem t79954_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,4,0,9,5,6] [] [] t79954 = true := by
  decide +kernel
def t79953 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79953_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,4,0,9,5,6] [10] [] t79953 = true := by
  decide +kernel
def t79952 : CertTree := (.conflictDup 4 6 8 10)
theorem t79952_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,4,0,10,5,6] [] [] t79952 = true := by
  decide +kernel
def t79951 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79951_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,4,10,0,5,6] [] [] t79951 = true := by
  decide +kernel
def t79950 : CertTree := (.conflictDup 1 3 5 7)
theorem t79950_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,4,0,0,5,6] [] [] t79950 = true := by
  decide +kernel
def t79949 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79949_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,4,0,0,5,6] [10] [] t79949 = true := by
  decide +kernel
def t79948 : CertTree := (.conflictDup 6 8 8 10)
theorem t79948_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,4,10,9,5,6] [] [] t79948 = true := by
  decide +kernel
def t79947 : CertTree := (.conflictDup 5 7 8 10)
theorem t79947_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,4,0,9,5,6] [] [] t79947 = true := by
  decide +kernel
def t79946 : CertTree := (.conflictDup 1 4 8 11)
theorem t79946_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,4,0,9,5,6] [] [] t79946 = true := by
  decide +kernel
def t79945 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79945_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,4,0,9,5,6] [10] [] t79945 = true := by
  decide +kernel
def t79944 : CertTree := (.conflictDup 3 5 8 10)
theorem t79944_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,4,0,10,5,6] [] [] t79944 = true := by
  decide +kernel
def t79943 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79943_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,4,10,0,5,6] [] [] t79943 = true := by
  decide +kernel
def t79942 : CertTree := (.conflictDup 0 3 5 7)
theorem t79942_ok : checkTreeNode 12 85 11 [1,2,10,8,7,9,4,0,0,5,6] [] [] t79942 = true := by
  decide +kernel
def t79941 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79941_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,4,0,0,5,6] [10] [] t79941 = true := by
  decide +kernel
def t79940 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79940_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,4,10,8,5,6] [] [] t79940 = true := by
  decide +kernel
def t79939 : CertTree := (.conflictDup 4 6 8 11)
theorem t79939_ok : checkTreeNode 12 85 11 [1,2,0,7,9,10,4,0,8,5,6] [] [] t79939 = true := by
  decide +kernel
def t79938 : CertTree := (.conflictDup 1 4 8 11)
theorem t79938_ok : checkTreeNode 12 85 11 [1,2,10,7,9,0,4,0,8,5,6] [] [] t79938 = true := by
  decide +kernel
def t79937 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79937_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,4,0,8,5,6] [10] [] t79937 = true := by
  decide +kernel
def t79936 : CertTree := (.conflictDup 5 8 8 11)
theorem t79936_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,4,8,10,5,6] [] [] t79936 = true := by
  decide +kernel
def t79935 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79935_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,4,8,0,5,6] [] [] t79935 = true := by
  decide +kernel
def t79934 : CertTree := (.conflictDup 1 3 6 8)
theorem t79934_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,4,8,0,5,6] [] [] t79934 = true := by
  decide +kernel
def t79933 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79933_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,4,8,0,5,6] [10] [] t79933 = true := by
  decide +kernel
def t79932 : CertTree := (.conflictDup 6 8 8 10)
theorem t79932_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,10,9,5,6] [] [] t79932 = true := by
  decide +kernel
def t79931 : CertTree := (.advance 9 11 t117923)
theorem t79931_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,4,0,9,5,6] [] [] t79931 = true := by
  dsimp only [t79931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117923_ok]
  decide +kernel
def t79930 : CertTree := (.conflictDup 0 4 8 11)
theorem t79930_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,4,0,9,5,6] [] [] t79930 = true := by
  decide +kernel
def t79929 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79929_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,0,9,5,6] [10] [] t79929 = true := by
  decide +kernel
def t79928 : CertTree := (.conflictDup 5 8 8 11)
theorem t79928_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,9,10,5,6] [] [] t79928 = true := by
  decide +kernel
def t79927 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t79927_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,4,9,0,5,6] [] [] t79927 = true := by
  decide +kernel
def t79926 : CertTree := (.conflictDup 0 3 6 8)
theorem t79926_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,4,9,0,5,6] [] [] t79926 = true := by
  decide +kernel
def t79925 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79925_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,4,9,0,5,6] [10] [] t79925 = true := by
  decide +kernel
def t79924 : CertTree := (.conflictDup 4 7 8 11)
theorem t79924_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,4,0,10,5,6] [] [] t79924 = true := by
  decide +kernel
def t79923 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79923_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,4,10,0,5,6] [] [] t79923 = true := by
  decide +kernel
def t79922 : CertTree := (.conflictDup 1 3 5 7)
theorem t79922_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,4,0,0,5,6] [] [] t79922 = true := by
  decide +kernel
def t79921 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79921_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,4,0,0,5,6] [10] [] t79921 = true := by
  decide +kernel
def t79920 : CertTree := (.conflictDup 6 8 8 10)
theorem t79920_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,4,10,9,5,6] [] [] t79920 = true := by
  decide +kernel
def t79919 : CertTree := (.conflictDup 5 7 8 10)
theorem t79919_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,4,0,9,5,6] [] [] t79919 = true := by
  decide +kernel
def t79918 : CertTree := (.conflictDup 0 4 8 11)
theorem t79918_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,4,0,9,5,6] [] [] t79918 = true := by
  decide +kernel
def t79917 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79917_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,4,0,9,5,6] [10] [] t79917 = true := by
  decide +kernel
def t79916 : CertTree := (.conflictDup 4 7 8 11)
theorem t79916_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,4,0,10,5,6] [] [] t79916 = true := by
  decide +kernel
def t79915 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79915_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,4,10,0,5,6] [] [] t79915 = true := by
  decide +kernel
def t79914 : CertTree := (.conflictDup 0 3 5 7)
theorem t79914_ok : checkTreeNode 12 85 11 [1,2,10,7,8,9,4,0,0,5,6] [] [] t79914 = true := by
  decide +kernel
def t79913 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79913_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,4,0,0,5,6] [10] [] t79913 = true := by
  decide +kernel
def t79912 : CertTree := (.conflictDup 4 7 7 10)
theorem t79912_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,4,10,6,5,7] [] [] t79912 = true := by
  decide +kernel
def t79911 : CertTree := (.conflictDup 3 5 8 11)
theorem t79911_ok : checkTreeNode 12 85 11 [1,2,0,10,8,9,4,0,6,5,7] [] [] t79911 = true := by
  decide +kernel
def t79910 : CertTree := (.conflictDup 1 3 9 11)
theorem t79910_ok : checkTreeNode 12 85 11 [1,2,10,0,8,9,4,0,6,5,7] [] [] t79910 = true := by
  decide +kernel
def t79909 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79909_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,4,0,6,5,7] [10] [] t79909 = true := by
  decide +kernel
def t79908 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t79908_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,10,6,5,7] [] [] t79908 = true := by
  decide +kernel
def t79907 : CertTree := (.conflictDup 4 6 8 11)
theorem t79907_ok : checkTreeNode 12 85 11 [1,2,0,9,8,10,4,0,6,5,7] [] [] t79907 = true := by
  decide +kernel
def t79906 : CertTree := (.conflictDup 1 3 9 11)
theorem t79906_ok : checkTreeNode 12 85 11 [1,2,10,9,8,0,4,0,6,5,7] [] [] t79906 = true := by
  decide +kernel
def t79905 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79905_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,4,0,6,5,7] [10] [] t79905 = true := by
  decide +kernel
def t79904 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t79904_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,4,10,6,5,7] [] [] t79904 = true := by
  decide +kernel
def t79903 : CertTree := (.conflictDup 3 5 8 11)
theorem t79903_ok : checkTreeNode 12 85 11 [1,2,0,8,10,9,4,0,6,5,7] [] [] t79903 = true := by
  decide +kernel
def t79902 : CertTree := (.conflictDup 1 3 9 11)
theorem t79902_ok : checkTreeNode 12 85 11 [1,2,10,8,0,9,4,0,6,5,7] [] [] t79902 = true := by
  decide +kernel
def t79901 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79901_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,4,0,6,5,7] [10] [] t79901 = true := by
  decide +kernel
def t79900 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t79900_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,10,6,5,7] [] [] t79900 = true := by
  decide +kernel
def t79899 : CertTree := (.advance 8 10 t117922)
theorem t79899_ok : checkTreeNode 12 85 11 [1,2,0,8,9,10,4,0,6,5,7] [] [] t79899 = true := by
  dsimp only [t79899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117922_ok]
  decide +kernel
def t79898 : CertTree := (.conflictDup 1 3 9 11)
theorem t79898_ok : checkTreeNode 12 85 11 [1,2,10,8,9,0,4,0,6,5,7] [] [] t79898 = true := by
  decide +kernel
def t79897 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79897_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,4,0,6,5,7] [10] [] t79897 = true := by
  decide +kernel
def t44081 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44081_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,9,7,5,6] [] [] t44081 = true := by
  decide +kernel
def t44080 : CertTree := (.branch false t79977 [(2,t79978),(3,t79979),(7,t79980)])
theorem t44080_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,4,0,7,5,6] [] [] t44080 = true := by
  dsimp only [t44080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79977_ok,t79978_ok,t79979_ok,t79980_ok]
  decide +kernel
def t44079 : CertTree := (.branch false t79973 [(2,t79974),(5,t79975),(7,t79976)])
theorem t44079_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,4,0,7,5,6] [] [] t44079 = true := by
  dsimp only [t44079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79973_ok,t79974_ok,t79975_ok,t79976_ok]
  decide +kernel
def t44078 : CertTree := (.conflictDup 1 3 9 11)
theorem t44078_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,4,0,7,5,6] [] [] t44078 = true := by
  decide +kernel
def t44077 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44077_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,0,7,5,6] [9] [] t44077 = true := by
  decide +kernel
def t44076 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44076_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,9,7,5,6] [] [] t44076 = true := by
  decide +kernel
def t44075 : CertTree := (.branch false t79969 [(2,t79970),(4,t79971),(7,t79972)])
theorem t44075_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,4,0,7,5,6] [] [] t44075 = true := by
  dsimp only [t44075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79969_ok,t79970_ok,t79971_ok,t79972_ok]
  decide +kernel
def t44074 : CertTree := (.branch false t79965 [(2,t79966),(5,t79967),(7,t79968)])
theorem t44074_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,4,0,7,5,6] [] [] t44074 = true := by
  dsimp only [t44074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79965_ok,t79966_ok,t79967_ok,t79968_ok]
  decide +kernel
def t44073 : CertTree := (.conflictDup 1 3 9 11)
theorem t44073_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,4,0,7,5,6] [] [] t44073 = true := by
  decide +kernel
def t44072 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44072_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,0,7,5,6] [9] [] t44072 = true := by
  decide +kernel
def t44071 : CertTree := (.conflictDup 6 8 8 10)
theorem t44071_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,9,8,5,6] [] [] t44071 = true := by
  decide +kernel
def t44070 : CertTree := (.conflictDup 5 7 8 10)
theorem t44070_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,4,0,8,5,6] [] [] t44070 = true := by
  decide +kernel
def t44069 : CertTree := (.branch false t79961 [(2,t79962),(5,t79963),(7,t79964)])
theorem t44069_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,4,0,8,5,6] [] [] t44069 = true := by
  dsimp only [t44069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79961_ok,t79962_ok,t79963_ok,t79964_ok]
  decide +kernel
def t44068 : CertTree := (.conflictDup 1 3 9 11)
theorem t44068_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,4,0,8,5,6] [] [] t44068 = true := by
  decide +kernel
def t44067 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44067_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,0,8,5,6] [9] [] t44067 = true := by
  decide +kernel
def t44066 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44066_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,8,9,5,6] [] [] t44066 = true := by
  decide +kernel
def t44065 : CertTree := (.branch false t79957 [(2,t79958),(3,t79959),(8,t79960)])
theorem t44065_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,4,8,0,5,6] [] [] t44065 = true := by
  dsimp only [t44065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79957_ok,t79958_ok,t79959_ok,t79960_ok]
  decide +kernel
def t44064 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44064_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,4,8,0,5,6] [] [] t44064 = true := by
  decide +kernel
def t44063 : CertTree := (.conflictDup 1 3 9 11)
theorem t44063_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,4,8,0,5,6] [] [] t44063 = true := by
  decide +kernel
def t44062 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44062_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,4,8,0,5,6] [9] [] t44062 = true := by
  decide +kernel
def t44061 : CertTree := (.branch false t79953 [(2,t79954),(3,t79955),(7,t79956)])
theorem t44061_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,0,9,5,6] [] [] t44061 = true := by
  dsimp only [t44061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79953_ok,t79954_ok,t79955_ok,t79956_ok]
  decide +kernel
def t44060 : CertTree := (.dual 5001 [(76,p 0x5cb4a05a4e2d261492913c718838c2),(227,p 0x5cb4a05a4e29261292912c518828c2),(606,p 0x14948b1c318818c2)] [])
theorem t44060_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,9,0,5,6] [] [] t44060 = true := by
  decide +kernel
def t44059 : CertTree := (.branch false t79949 [(2,t79950),(7,t79951),(8,t79952)])
theorem t44059_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,4,0,0,5,6] [] [] t44059 = true := by
  dsimp only [t44059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79949_ok,t79950_ok,t79951_ok,t79952_ok]
  decide +kernel
def t44058 : CertTree := (.conflictDup 1 3 9 11)
theorem t44058_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,4,0,0,5,6] [] [] t44058 = true := by
  decide +kernel
def t44057 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t44057_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,4,0,0,5,6] [9] [] t44057 = true := by
  decide +kernel
def t44056 : CertTree := (.branch false t79945 [(2,t79946),(5,t79947),(7,t79948)])
theorem t44056_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,0,9,5,6] [] [] t44056 = true := by
  dsimp only [t44056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79945_ok,t79946_ok,t79947_ok,t79948_ok]
  decide +kernel
def t44055 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44055_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,9,0,5,6] [] [] t44055 = true := by
  decide +kernel
def t44054 : CertTree := (.branch false t79941 [(2,t79942),(7,t79943),(8,t79944)])
theorem t44054_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,4,0,0,5,6] [] [] t44054 = true := by
  dsimp only [t44054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79941_ok,t79942_ok,t79943_ok,t79944_ok]
  decide +kernel
def t44053 : CertTree := (.conflictDup 1 3 9 11)
theorem t44053_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,4,0,0,5,6] [] [] t44053 = true := by
  decide +kernel
def t44052 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44052_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,4,0,0,5,6] [9] [] t44052 = true := by
  decide +kernel
def t44051 : CertTree := (.conflictDup 6 8 8 10)
theorem t44051_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,9,8,5,6] [] [] t44051 = true := by
  decide +kernel
def t44050 : CertTree := (.conflictDup 5 7 8 10)
theorem t44050_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,4,0,8,5,6] [] [] t44050 = true := by
  decide +kernel
def t44049 : CertTree := (.branch false t79937 [(2,t79938),(5,t79939),(7,t79940)])
theorem t44049_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,4,0,8,5,6] [] [] t44049 = true := by
  dsimp only [t44049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79937_ok,t79938_ok,t79939_ok,t79940_ok]
  decide +kernel
def t44048 : CertTree := (.conflictDup 1 3 9 11)
theorem t44048_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,4,0,8,5,6] [] [] t44048 = true := by
  decide +kernel
def t44047 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44047_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,0,8,5,6] [9] [] t44047 = true := by
  decide +kernel
def t44046 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44046_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,8,9,5,6] [] [] t44046 = true := by
  decide +kernel
def t44045 : CertTree := (.branch false t79933 [(2,t79934),(4,t79935),(8,t79936)])
theorem t44045_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,4,8,0,5,6] [] [] t44045 = true := by
  dsimp only [t44045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79933_ok,t79934_ok,t79935_ok,t79936_ok]
  decide +kernel
def t44044 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44044_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,4,8,0,5,6] [] [] t44044 = true := by
  decide +kernel
def t44043 : CertTree := (.conflictDup 1 3 9 11)
theorem t44043_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,4,8,0,5,6] [] [] t44043 = true := by
  decide +kernel
def t44042 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44042_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,4,8,0,5,6] [9] [] t44042 = true := by
  decide +kernel
def t44041 : CertTree := (.branch false t79929 [(2,t79930),(4,t79931),(7,t79932)])
theorem t44041_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,0,9,5,6] [] [] t44041 = true := by
  dsimp only [t44041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79929_ok,t79930_ok,t79931_ok,t79932_ok]
  decide +kernel
def t44040 : CertTree := (.branch false t79925 [(2,t79926),(4,t79927),(8,t79928)])
theorem t44040_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,9,0,5,6] [] [] t44040 = true := by
  dsimp only [t44040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79925_ok,t79926_ok,t79927_ok,t79928_ok]
  decide +kernel
def t44039 : CertTree := (.branch false t79921 [(2,t79922),(7,t79923),(8,t79924)])
theorem t44039_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,4,0,0,5,6] [] [] t44039 = true := by
  dsimp only [t44039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79921_ok,t79922_ok,t79923_ok,t79924_ok]
  decide +kernel
def t44038 : CertTree := (.conflictDup 1 3 9 11)
theorem t44038_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,4,0,0,5,6] [] [] t44038 = true := by
  decide +kernel
def t44037 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44037_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,4,0,0,5,6] [9] [] t44037 = true := by
  decide +kernel
def t44036 : CertTree := (.branch false t79917 [(2,t79918),(5,t79919),(7,t79920)])
theorem t44036_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,0,9,5,6] [] [] t44036 = true := by
  dsimp only [t44036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79917_ok,t79918_ok,t79919_ok,t79920_ok]
  decide +kernel
def t44035 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44035_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,9,0,5,6] [] [] t44035 = true := by
  decide +kernel
def t44034 : CertTree := (.branch false t79913 [(2,t79914),(7,t79915),(8,t79916)])
theorem t44034_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,4,0,0,5,6] [] [] t44034 = true := by
  dsimp only [t44034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79913_ok,t79914_ok,t79915_ok,t79916_ok]
  decide +kernel
def t44033 : CertTree := (.conflictDup 1 3 9 11)
theorem t44033_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,4,0,0,5,6] [] [] t44033 = true := by
  decide +kernel
def t44032 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44032_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,4,0,0,5,6] [9] [] t44032 = true := by
  decide +kernel
def t44031 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44031_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,9,6,5,7] [] [] t44031 = true := by
  decide +kernel
def t44030 : CertTree := (.branch false t79909 [(2,t79910),(3,t79911),(7,t79912)])
theorem t44030_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,4,0,6,5,7] [] [] t44030 = true := by
  dsimp only [t44030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79909_ok,t79910_ok,t79911_ok,t79912_ok]
  decide +kernel
def t44029 : CertTree := (.branch false t79905 [(2,t79906),(5,t79907),(7,t79908)])
theorem t44029_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,4,0,6,5,7] [] [] t44029 = true := by
  dsimp only [t44029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79905_ok,t79906_ok,t79907_ok,t79908_ok]
  decide +kernel
def t44028 : CertTree := (.conflictDup 0 3 9 11)
theorem t44028_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,4,0,6,5,7] [] [] t44028 = true := by
  decide +kernel
def t44027 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44027_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,4,0,6,5,7] [9] [] t44027 = true := by
  decide +kernel
def t44026 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44026_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,9,6,5,7] [] [] t44026 = true := by
  decide +kernel
def t44025 : CertTree := (.branch false t79901 [(2,t79902),(4,t79903),(7,t79904)])
theorem t44025_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,4,0,6,5,7] [] [] t44025 = true := by
  dsimp only [t44025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79901_ok,t79902_ok,t79903_ok,t79904_ok]
  decide +kernel
def t44024 : CertTree := (.branch false t79897 [(2,t79898),(5,t79899),(7,t79900)])
theorem t44024_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,4,0,6,5,7] [] [] t44024 = true := by
  dsimp only [t44024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79897_ok,t79898_ok,t79899_ok,t79900_ok]
  decide +kernel
def t44023 : CertTree := (.conflictDup 0 3 9 11)
theorem t44023_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,4,0,6,5,7] [] [] t44023 = true := by
  decide +kernel
def t44022 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44022_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,4,0,6,5,7] [9] [] t44022 = true := by
  decide +kernel
def t44021 : CertTree := (.conflictDup 6 8 8 10)
theorem t44021_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,4,9,8,5,7] [] [] t44021 = true := by
  decide +kernel
def t44020 : CertTree := (.dual 10002 [(439,p 0x2e5a0e2d061482913c718838c2),(87,p 0x2e5a0e290610828f24418820c2),(965,p 0x890838b1c318818c2)] [])
theorem t44020_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,4,0,8,5,7] [] [] t44020 = true := by
  decide +kernel
def t44019 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t44019_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,4,0,8,5,7] [] [] t44019 = true := by
  decide +kernel
def t44018 : CertTree := (.conflictDup 0 3 9 11)
theorem t44018_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,4,0,8,5,7] [] [] t44018 = true := by
  decide +kernel
def t44017 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t44017_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,4,0,8,5,7] [9] [] t44017 = true := by
  decide +kernel
def t44016 : CertTree := (.conflictDup 6 8 8 10)
theorem t44016_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,4,9,8,5,7] [] [] t44016 = true := by
  decide +kernel
def t44015 : CertTree := (.conflictDup 5 7 8 10)
theorem t44015_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,4,0,8,5,7] [] [] t44015 = true := by
  decide +kernel
def t44014 : CertTree := (.dual 9 [(1,p 0x2e520e44831439882c518828c2)] [])
theorem t44014_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,4,0,8,5,7] [] [] t44014 = true := by
  decide +kernel
def t44013 : CertTree := (.conflictDup 0 3 9 11)
theorem t44013_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,4,0,8,5,7] [] [] t44013 = true := by
  decide +kernel
def t44012 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44012_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,4,0,8,5,7] [9] [] t44012 = true := by
  decide +kernel
def t22280 : CertTree := (.conflictDup 6 8 8 10)
theorem t22280_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,8,7,5,6] [] [] t22280 = true := by
  decide +kernel
def t22279 : CertTree := (.conflictDup 5 7 8 10)
theorem t22279_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,4,0,7,5,6] [] [] t22279 = true := by
  decide +kernel
def t22278 : CertTree := (.branch false t44077 [(2,t44078),(3,t44079),(5,t44080),(7,t44081)])
theorem t22278_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,4,0,7,5,6] [] [] t22278 = true := by
  dsimp only [t22278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44077_ok,t44078_ok,t44079_ok,t44080_ok,t44081_ok]
  decide +kernel
def t22277 : CertTree := (.branch false t44072 [(2,t44073),(4,t44074),(5,t44075),(7,t44076)])
theorem t22277_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,4,0,7,5,6] [] [] t22277 = true := by
  dsimp only [t22277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44072_ok,t44073_ok,t44074_ok,t44075_ok,t44076_ok]
  decide +kernel
def t22276 : CertTree := (.conflictDup 0 3 9 11)
theorem t22276_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,4,0,7,5,6] [] [] t22276 = true := by
  decide +kernel
def t22275 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22275_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,0,7,5,6] [8] [] t22275 = true := by
  decide +kernel
def t22274 : CertTree := (.branch false t44067 [(2,t44068),(3,t44069),(5,t44070),(7,t44071)])
theorem t22274_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,8,5,6] [] [] t22274 = true := by
  dsimp only [t22274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44067_ok,t44068_ok,t44069_ok,t44070_ok,t44071_ok]
  decide +kernel
def t22273 : CertTree := (.branch false t44062 [(2,t44063),(3,t44064),(5,t44065),(8,t44066)])
theorem t22273_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,8,0,5,6] [] [] t22273 = true := by
  dsimp only [t22273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44062_ok,t44063_ok,t44064_ok,t44065_ok,t44066_ok]
  decide +kernel
def t22272 : CertTree := (.branch false t44057 [(2,t44058),(3,t44059),(7,t44060),(8,t44061)])
theorem t22272_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,4,0,0,5,6] [] [] t22272 = true := by
  dsimp only [t22272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44057_ok,t44058_ok,t44059_ok,t44060_ok,t44061_ok]
  decide +kernel
def t22271 : CertTree := (.branch false t44052 [(2,t44053),(5,t44054),(7,t44055),(8,t44056)])
theorem t22271_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,4,0,0,5,6] [] [] t22271 = true := by
  dsimp only [t22271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44052_ok,t44053_ok,t44054_ok,t44055_ok,t44056_ok]
  decide +kernel
def t22270 : CertTree := (.conflictDup 0 3 9 11)
theorem t22270_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,4,0,0,5,6] [] [] t22270 = true := by
  decide +kernel
def t22269 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22269_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,4,0,0,5,6] [8] [] t22269 = true := by
  decide +kernel
def t22268 : CertTree := (.branch false t44047 [(2,t44048),(4,t44049),(5,t44050),(7,t44051)])
theorem t22268_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,0,8,5,6] [] [] t22268 = true := by
  dsimp only [t22268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44047_ok,t44048_ok,t44049_ok,t44050_ok,t44051_ok]
  decide +kernel
def t22267 : CertTree := (.branch false t44042 [(2,t44043),(4,t44044),(5,t44045),(8,t44046)])
theorem t22267_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,8,0,5,6] [] [] t22267 = true := by
  dsimp only [t22267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44042_ok,t44043_ok,t44044_ok,t44045_ok,t44046_ok]
  decide +kernel
def t22266 : CertTree := (.branch false t44037 [(2,t44038),(4,t44039),(7,t44040),(8,t44041)])
theorem t22266_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,4,0,0,5,6] [] [] t22266 = true := by
  dsimp only [t22266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44037_ok,t44038_ok,t44039_ok,t44040_ok,t44041_ok]
  decide +kernel
def t22265 : CertTree := (.branch false t44032 [(2,t44033),(5,t44034),(7,t44035),(8,t44036)])
theorem t22265_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,4,0,0,5,6] [] [] t22265 = true := by
  dsimp only [t22265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44032_ok,t44033_ok,t44034_ok,t44035_ok,t44036_ok]
  decide +kernel
def t22264 : CertTree := (.conflictDup 0 3 9 11)
theorem t22264_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,4,0,0,5,6] [] [] t22264 = true := by
  decide +kernel
def t22263 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t22263_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,4,0,0,5,6] [8] [] t22263 = true := by
  decide +kernel
def t22262 : CertTree := (.conflictDup 6 8 9 11)
theorem t22262_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,8,6,5,7] [] [] t22262 = true := by
  decide +kernel
def t22261 : CertTree := (.conflictDup 5 7 9 11)
theorem t22261_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,4,0,6,5,7] [] [] t22261 = true := by
  decide +kernel
def t22260 : CertTree := (.branch false t44027 [(2,t44028),(3,t44029),(5,t44030),(7,t44031)])
theorem t22260_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,4,0,6,5,7] [] [] t22260 = true := by
  dsimp only [t22260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44027_ok,t44028_ok,t44029_ok,t44030_ok,t44031_ok]
  decide +kernel
def t22259 : CertTree := (.branch false t44022 [(2,t44023),(4,t44024),(5,t44025),(7,t44026)])
theorem t22259_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,4,0,6,5,7] [] [] t22259 = true := by
  dsimp only [t22259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44022_ok,t44023_ok,t44024_ok,t44025_ok,t44026_ok]
  decide +kernel
def t22258 : CertTree := (.conflictDup 0 3 8 10)
theorem t22258_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,4,0,6,5,7] [] [] t22258 = true := by
  decide +kernel
def t22257 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22257_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,4,0,6,5,7] [8] [] t22257 = true := by
  decide +kernel
def t22256 : CertTree := (.branch false t44017 [(2,t44018),(3,t44019),(4,t44020),(7,t44021)])
theorem t22256_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,0,8,5,7] [] [] t22256 = true := by
  dsimp only [t22256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44017_ok,t44018_ok,t44019_ok,t44020_ok,t44021_ok]
  decide +kernel
def t22255 : CertTree := (.conflictDup 6 8 9 11)
theorem t22255_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,8,0,5,7] [] [] t22255 = true := by
  decide +kernel
def t22254 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d061482933c718838c2),(1250,p 0x2e890838b1c318818c2)] [])
theorem t22254_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,4,0,0,5,7] [] [] t22254 = true := by
  decide +kernel
def t22253 : CertTree := (.dual 6 [(1,p 0xbaa4a0e21061e394824418820c2)] [])
theorem t22253_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,4,0,0,5,7] [] [] t22253 = true := by
  decide +kernel
def t22252 : CertTree := (.conflictDup 1 3 5 7)
theorem t22252_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,4,0,0,5,7] [] [] t22252 = true := by
  decide +kernel
def t22251 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t22251_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,0,0,5,7] [8] [] t22251 = true := by
  decide +kernel
def t22250 : CertTree := (.branch false t44012 [(2,t44013),(3,t44014),(5,t44015),(7,t44016)])
theorem t22250_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,0,8,5,7] [] [] t22250 = true := by
  dsimp only [t22250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44012_ok,t44013_ok,t44014_ok,t44015_ok,t44016_ok]
  decide +kernel
def t22249 : CertTree := (.conflictDup 6 8 9 11)
theorem t22249_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,8,0,5,7] [] [] t22249 = true := by
  decide +kernel
def t22248 : CertTree := (.conflictDup 5 7 9 11)
theorem t22248_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,4,0,0,5,7] [] [] t22248 = true := by
  decide +kernel
def t22247 : CertTree := (.dual 10001 [(118,p 0xbae5a0e54931441883c718838c2),(470,p 0xbae5a0e4c8314398834518828c2),(353,p 0xbae520e448314398834518828c2)] [])
theorem t22247_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,4,0,0,5,7] [] [] t22247 = true := by
  decide +kernel
def t22246 : CertTree := (.dual 10000 [(909,p 0xbaa520e44731468a41852082902),(1364,p 0xaa2420e3c63142108),(454,p 0xa9084063182108)] [])
theorem t22246_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,4,0,0,5,7] [] [] t22246 = true := by
  decide +kernel
def t22245 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22245_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,0,0,5,7] [8] [] t22245 = true := by
  decide +kernel
def t10783 : CertTree := (.branch false t22275 [(2,t22276),(3,t22277),(4,t22278),(5,t22279),(7,t22280)])
theorem t10783_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,7,5,6] [] [] t10783 = true := by
  dsimp only [t10783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22275_ok,t22276_ok,t22277_ok,t22278_ok,t22279_ok,t22280_ok]
  decide +kernel
def t10782 : CertTree := (.conflictDup 6 8 9 11)
theorem t10782_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,7,0,5,6] [] [] t10782 = true := by
  decide +kernel
def t10781 : CertTree := (.conflictDup 5 7 9 11)
theorem t10781_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,4,0,0,5,6] [] [] t10781 = true := by
  decide +kernel
def t10780 : CertTree := (.branch false t22269 [(2,t22270),(3,t22271),(5,t22272),(7,t22273),(8,t22274)])
theorem t10780_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,4,0,0,5,6] [] [] t10780 = true := by
  dsimp only [t10780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22269_ok,t22270_ok,t22271_ok,t22272_ok,t22273_ok,t22274_ok]
  decide +kernel
def t10779 : CertTree := (.branch false t22263 [(2,t22264),(4,t22265),(5,t22266),(7,t22267),(8,t22268)])
theorem t10779_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,4,0,0,5,6] [] [] t10779 = true := by
  dsimp only [t10779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22263_ok,t22264_ok,t22265_ok,t22266_ok,t22267_ok,t22268_ok]
  decide +kernel
def t10778 : CertTree := (.dual 9999 [(588,p 0x175ca41c89e58a41852082902),(1765,p 0x1544841c7962108),(1765,p 0x4c84206962108),(1764,p 0x6962108)] [])
theorem t10778_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,4,0,0,5,6] [] [] t10778 = true := by
  decide +kernel
def t10777 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t10777_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,0,5,6] [7] [] t10777 = true := by
  decide +kernel
def t10776 : CertTree := (.branch false t22257 [(2,t22258),(3,t22259),(4,t22260),(5,t22261),(7,t22262)])
theorem t10776_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,6,5,7] [] [] t10776 = true := by
  dsimp only [t10776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22257_ok,t22258_ok,t22259_ok,t22260_ok,t22261_ok,t22262_ok]
  decide +kernel
def t10775 : CertTree := (.conflictDup 6 8 8 10)
theorem t10775_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,7,6,5,0] [] [] t10775 = true := by
  decide +kernel
def t10774 : CertTree := (.conflictDup 5 7 8 10)
theorem t10774_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,4,0,6,5,0] [] [] t10774 = true := by
  decide +kernel
def t10773 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c990628f2c518828c2),(834,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t10773_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,4,0,6,5,0] [] [] t10773 = true := by
  decide +kernel
def t10772 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10772_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,4,0,6,5,0] [] [] t10772 = true := by
  decide +kernel
def t10771 : CertTree := (.dual 10000 [(64,p 0x5cb5a85ad25c941c89e68c41852082902),(1019,p 0x5cb5a85ad25c941c89e68a41842082102),(63,p 0x5cb5a85ad24c941c89e68a41842082102),(128,p 0x5cb5a85ad24c841c89e58841842082102),(382,p 0x5cb5a85ad244841c79a2908),(382,p 0xb96b50842069a2108),(64,p 0x5ad621081a314a),(382,p 0x5ad621081a294a),(2739,p 0x5ad6)] [])
theorem t10771_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,4,0,6,5,0] [] [] t10771 = true := by
  decide +kernel
def t10770 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t10770_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,4,0,6,5,0] [7] [] t10770 = true := by
  decide +kernel
def t10769 : CertTree := (.branch false t22251 [(2,t22252),(3,t22253),(4,t22254),(7,t22255),(8,t22256)])
theorem t10769_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,0,0,5,7] [] [] t10769 = true := by
  dsimp only [t10769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22251_ok,t22252_ok,t22253_ok,t22254_ok,t22255_ok,t22256_ok]
  decide +kernel
def t10768 : CertTree := (.dual 10006 [(426,p 0x5cb5a85ad25cb41c5a0c4cf3c618830c2),(638,p 0x5cb5a85ad254941c420c3cd24418820c2),(213,p 0x5cb5a842103491c318818c2)] [])
theorem t10768_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,0,7,5,0] [] [] t10768 = true := by
  decide +kernel
def t10767 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t10767_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,7,0,5,0] [] [] t10767 = true := by
  decide +kernel
def t10766 : CertTree := (.dual 10000 [(106,p 0x5cb5a8bae5a0e2d0616829144718838c2),(639,p 0x5cb5a8bae5a0e210610828f2c518828c2),(851,p 0x172d6a2e890838b1c318818c2),(106,p 0x5cb5a84a52),(3298,p 0x5ad6)] [])
theorem t10766_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,4,0,0,5,0] [] [] t10766 = true := by
  decide +kernel
def t10765 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t10765_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,4,0,0,5,0] [] [] t10765 = true := by
  decide +kernel
def t10764 : CertTree := (.conflictDup 0 3 5 7)
theorem t10764_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,4,0,0,5,0] [] [] t10764 = true := by
  decide +kernel
def t10763 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t10763_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,0,0,5,0] [7] [] t10763 = true := by
  decide +kernel
def t10762 : CertTree := (.branch false t22245 [(2,t22246),(3,t22247),(5,t22248),(7,t22249),(8,t22250)])
theorem t10762_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,0,0,5,7] [] [] t10762 = true := by
  dsimp only [t10762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22245_ok,t22246_ok,t22247_ok,t22248_ok,t22249_ok,t22250_ok]
  decide +kernel
def t10761 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c990628f2c518828c2),(834,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t10761_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,0,7,5,0] [] [] t10761 = true := by
  decide +kernel
def t10760 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t10760_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,7,0,5,0] [] [] t10760 = true := by
  decide +kernel
def t10759 : CertTree := (.dual 10000 [(106,p 0x5cb5a8bae5a0e2d0616829144718838c2),(639,p 0x5cb5a8bae5a0e210610828f2c518828c2),(851,p 0x172d6a2e890838b1c318818c2),(106,p 0x5cb5a84a52),(3298,p 0x5ad6)] [])
theorem t10759_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,4,0,0,5,0] [] [] t10759 = true := by
  decide +kernel
def t10758 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10758_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,4,0,0,5,0] [] [] t10758 = true := by
  decide +kernel
def t10757 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e4c831478c41852082902),(1,p 0x5cb5a8ba2420e3c63142908)] [])
theorem t10757_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,4,0,0,5,0] [] [] t10757 = true := by
  decide +kernel
def t10756 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f34518828c2),(1,p 0xb96b5175c941c88e628d2c418820c2),(2,p 0xb96b5175c841c88e628d24418820c2),(3,p 0xb96b51744841c78c628b1c318818c2),(1,p 0x172d6a1084063182108),(15,p 0x5ad6)] [])
theorem t10756_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,0,0,5,0] [7] [] t10756 = true := by
  decide +kernel
def t4411 : CertTree := (.branch false t10777 [(2,t10778),(3,t10779),(4,t10780),(5,t10781),(7,t10782),(8,t10783)])
theorem t4411_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,0,5,6] [] [] t4411 = true := by
  dsimp only [t4411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10777_ok,t10778_ok,t10779_ok,t10780_ok,t10781_ok,t10782_ok,t10783_ok]
  decide +kernel
def t4410 : CertTree := (.branch false t10770 [(2,t10771),(3,t10772),(4,t10773),(5,t10774),(7,t10775),(10,t10776)])
theorem t4410_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,6,5,0] [] [] t4410 = true := by
  dsimp only [t4410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10770_ok,t10771_ok,t10772_ok,t10773_ok,t10774_ok,t10775_ok,t10776_ok]
  decide +kernel
def t4409 : CertTree := (.dual 10000 [(263,p 0xb96b5172d2816939544f34518828c2),(263,p 0xb96b5172d2816939344f34518828c2),(263,p 0xb96b5172d2816939344f2c518828c2),(264,p 0xb96b51729281293913cb24418820c2),(263,p 0x172d6a1294912c91c318818c2)] [])
theorem t4409_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,6,0,5,0] [] [] t4409 = true := by
  decide +kernel
def t4408 : CertTree := (.branch false t10763 [(2,t10764),(3,t10765),(4,t10766),(7,t10767),(8,t10768),(10,t10769)])
theorem t4408_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,4,0,0,5,0] [] [] t4408 = true := by
  dsimp only [t4408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10763_ok,t10764_ok,t10765_ok,t10766_ok,t10767_ok,t10768_ok,t10769_ok]
  decide +kernel
def t4407 : CertTree := (.branch false t10756 [(2,t10757),(3,t10758),(5,t10759),(7,t10760),(8,t10761),(10,t10762)])
theorem t4407_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,4,0,0,5,0] [] [] t4407 = true := by
  dsimp only [t4407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10756_ok,t10757_ok,t10758_ok,t10759_ok,t10760_ok,t10761_ok,t10762_ok]
  decide +kernel
def t4406 : CertTree := (.dual 7 [(1,p 0xb96b51754a41c89e39482c418820c2)] [])
theorem t4406_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,4,0,0,5,0] [] [] t4406 = true := by
  decide +kernel
def t4405 : CertTree := (.dual 10002 [(1429,p 0xb96b51744841c79a58841842082102),(2857,p 0xb96b51544841c7962108)] [])
theorem t4405_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,4,0,0,5,0] [] [] t4405 = true := by
  decide +kernel
def t4404 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t4404_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,0,5,0] [6] [] t4404 = true := by
  decide +kernel
def t1539 : CertTree := (.dual 40 [(2,p 0x175d72d282689e68a41852082902),(1,p 0x175d72d282689e68a41842082102),(3,p 0x175d725282289e58841842082102),(1,p 0x5d74c94a089e314a),(4,p 0x175c94a479a294a)] [])
theorem t1539_ok : checkTreeNode 12 85 6 [1,2,5,0,0,0,0,4,0,0,0] [] [] t1539 = true := by
  decide +kernel
def t1538 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d344f34518828c2),(1,p 0x2ebae5a504d13cd2c418820c2),(2,p 0x2ebae5a504513cd24418820c2),(3,p 0xbae5a5244f34b1c318818c2),(1,p 0x172d4a1e6962108),(15,p 0x5ad6)] [])
theorem t1538_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,4,0,0,0] [5] [] t1538 = true := by
  decide +kernel
def t1536 : CertTree := (.branch false t4404 [(2,t4405),(3,t4406),(4,t4407),(5,t4408),(7,t4409),(8,t4410),(10,t4411)])
theorem t1536_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,4,0,0,5,0] [] [] t1536 = true := by
  dsimp only [t1536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4404_ok,t4405_ok,t4406_ok,t4407_ok,t4408_ok,t4409_ok,t4410_ok,t4411_ok]
  decide +kernel
end Pure12L85
