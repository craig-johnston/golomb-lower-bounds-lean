import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211255 : CertTree := (.conflictDup 0 5 7 11)
theorem t211255_ok : checkTreeNode 12 85 21 [1,6,9,12,5,14,4,20,3,8,2] [] [] t211255 = true := by
  decide +kernel
def t211254 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211254_ok : checkTreeNode 12 85 21 [1,6,9,12,5,14,4,0,3,8,2] [20] [] t211254 = true := by
  decide +kernel
def t211246 : CertTree := (.branch false t211254 [(7,t211255)])
theorem t211246_ok : checkTreeNode 12 85 20 [1,6,9,12,5,14,4,0,3,8,2] [] [] t211246 = true := by
  dsimp only [t211246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211254_ok,t211255_ok]
  decide +kernel
def t211195 : CertTree := (.advance 4 6 t211246)
theorem t211195_ok : checkTreeNode 12 85 19 [1,6,9,12,5,14,4,0,3,8,2] [] [] t211195 = true := by
  dsimp only [t211195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211246_ok]
  decide +kernel
def t211075 : CertTree := (.advance 5 7 t211195)
theorem t211075_ok : checkTreeNode 12 85 18 [1,6,9,12,5,14,4,0,3,8,2] [] [] t211075 = true := by
  dsimp only [t211075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211195_ok]
  decide +kernel
def t210741 : CertTree := (.advance 3 5 t211075)
theorem t210741_ok : checkTreeNode 12 85 17 [1,6,9,12,5,14,4,0,3,8,2] [] [] t210741 = true := by
  dsimp only [t210741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211075_ok]
  decide +kernel
def t209785 : CertTree := (.conflictDup 3 6 7 10)
theorem t209785_ok : checkTreeNode 12 85 16 [1,6,0,9,5,12,4,15,3,8,2] [] [] t209785 = true := by
  decide +kernel
def t209784 : CertTree := (.conflictDup 1 3 4 7)
theorem t209784_ok : checkTreeNode 12 85 16 [1,6,15,9,5,12,4,0,3,8,2] [] [] t209784 = true := by
  decide +kernel
def t209783 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209783_ok : checkTreeNode 12 85 16 [1,6,0,9,5,12,4,0,3,8,2] [15] [] t209783 = true := by
  decide +kernel
def t209782 : CertTree := (.conflictDup 0 4 7 11)
theorem t209782_ok : checkTreeNode 12 85 16 [1,6,12,9,5,0,4,15,3,8,2] [] [] t209782 = true := by
  decide +kernel
def t209781 : CertTree := (.conflictDup 0 3 5 7)
theorem t209781_ok : checkTreeNode 12 85 16 [1,6,12,9,5,15,4,0,3,8,2] [] [] t209781 = true := by
  decide +kernel
def t209780 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209780_ok : checkTreeNode 12 85 16 [1,6,12,9,5,0,4,0,3,8,2] [15] [] t209780 = true := by
  decide +kernel
def t209779 : CertTree := (.advance 0 3 t210741)
theorem t209779_ok : checkTreeNode 12 85 16 [1,6,9,12,5,14,4,0,3,8,2] [] [] t209779 = true := by
  dsimp only [t209779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210741_ok]
  decide +kernel
def t206379 : CertTree := (.conflictDup 3 5 7 9)
theorem t206379_ok : checkTreeNode 12 85 15 [1,7,0,6,11,5,4,14,3,10,2] [] [] t206379 = true := by
  decide +kernel
def t206378 : CertTree := (.conflictDup 2 4 4 7)
theorem t206378_ok : checkTreeNode 12 85 15 [1,7,14,6,11,5,4,0,3,10,2] [] [] t206378 = true := by
  decide +kernel
def t206377 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206377_ok : checkTreeNode 12 85 15 [1,7,0,6,11,5,4,0,3,10,2] [14] [] t206377 = true := by
  decide +kernel
def t206376 : CertTree := (.conflictDup 2 4 7 9)
theorem t206376_ok : checkTreeNode 12 85 15 [1,7,11,6,0,5,4,14,3,10,2] [] [] t206376 = true := by
  decide +kernel
def t206375 : CertTree := (.conflictDup 0 3 4 6)
theorem t206375_ok : checkTreeNode 12 85 15 [1,7,11,6,14,5,4,0,3,10,2] [] [] t206375 = true := by
  decide +kernel
def t206374 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206374_ok : checkTreeNode 12 85 15 [1,7,11,6,0,5,4,0,3,10,2] [14] [] t206374 = true := by
  decide +kernel
def t206373 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t206373_ok : checkTreeNode 12 85 15 [1,6,0,8,11,5,4,14,3,10,2] [] [] t206373 = true := by
  decide +kernel
def t206372 : CertTree := (.conflictDup 1 3 4 7)
theorem t206372_ok : checkTreeNode 12 85 15 [1,6,14,8,11,5,4,0,3,10,2] [] [] t206372 = true := by
  decide +kernel
def t206371 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206371_ok : checkTreeNode 12 85 15 [1,6,0,8,11,5,4,0,3,10,2] [14] [] t206371 = true := by
  decide +kernel
def t206370 : CertTree := (.conflictDup 1 3 7 9)
theorem t206370_ok : checkTreeNode 12 85 15 [1,6,11,8,0,5,4,14,3,10,2] [] [] t206370 = true := by
  decide +kernel
def t206369 : CertTree := (.conflictDup 2 4 4 6)
theorem t206369_ok : checkTreeNode 12 85 15 [1,6,11,8,14,5,4,0,3,10,2] [] [] t206369 = true := by
  decide +kernel
def t206368 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206368_ok : checkTreeNode 12 85 15 [1,6,11,8,0,5,4,0,3,10,2] [14] [] t206368 = true := by
  decide +kernel
def t206367 : CertTree := (.conflictDup 2 4 7 9)
theorem t206367_ok : checkTreeNode 12 85 15 [1,12,7,10,5,0,4,14,3,6,2] [] [] t206367 = true := by
  decide +kernel
def t206366 : CertTree := (.conflictDup 1 3 4 6)
theorem t206366_ok : checkTreeNode 12 85 15 [1,12,7,10,5,14,4,0,3,6,2] [] [] t206366 = true := by
  decide +kernel
def t206365 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206365_ok : checkTreeNode 12 85 15 [1,12,7,10,5,0,4,0,3,6,2] [14] [] t206365 = true := by
  decide +kernel
def t206364 : CertTree := (.branch false t209783 [(2,t209784),(7,t209785)])
theorem t206364_ok : checkTreeNode 12 85 15 [1,6,0,9,5,12,4,0,3,8,2] [] [] t206364 = true := by
  dsimp only [t206364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209783_ok,t209784_ok,t209785_ok]
  decide +kernel
def t206363 : CertTree := (.branch false t209780 [(5,t209781),(7,t209782)])
theorem t206363_ok : checkTreeNode 12 85 15 [1,6,12,9,5,0,4,0,3,8,2] [] [] t206363 = true := by
  dsimp only [t206363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209780_ok,t209781_ok,t209782_ok]
  decide +kernel
def t206362 : CertTree := (.conflictDup 1 4 7 11)
theorem t206362_ok : checkTreeNode 12 85 15 [1,6,9,12,5,0,4,14,3,8,2] [] [] t206362 = true := by
  decide +kernel
def t206361 : CertTree := (.advance 1 3 t209779)
theorem t206361_ok : checkTreeNode 12 85 15 [1,6,9,12,5,14,4,0,3,8,2] [] [] t206361 = true := by
  dsimp only [t206361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209779_ok]
  decide +kernel
def t206360 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206360_ok : checkTreeNode 12 85 15 [1,6,9,12,5,0,4,0,3,8,2] [14] [] t206360 = true := by
  decide +kernel
def t196941 : CertTree := (.branch false t206377 [(2,t206378),(7,t206379)])
theorem t196941_ok : checkTreeNode 12 85 14 [1,7,0,6,11,5,4,0,3,10,2] [] [] t196941 = true := by
  dsimp only [t196941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206377_ok,t206378_ok,t206379_ok]
  decide +kernel
def t196940 : CertTree := (.branch false t206374 [(4,t206375),(7,t206376)])
theorem t196940_ok : checkTreeNode 12 85 14 [1,7,11,6,0,5,4,0,3,10,2] [] [] t196940 = true := by
  dsimp only [t196940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206374_ok,t206375_ok,t206376_ok]
  decide +kernel
def t196939 : CertTree := (.branch false t206371 [(2,t206372),(7,t206373)])
theorem t196939_ok : checkTreeNode 12 85 14 [1,6,0,8,11,5,4,0,3,10,2] [] [] t196939 = true := by
  dsimp only [t196939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206371_ok,t206372_ok,t206373_ok]
  decide +kernel
def t196938 : CertTree := (.branch false t206368 [(4,t206369),(7,t206370)])
theorem t196938_ok : checkTreeNode 12 85 14 [1,6,11,8,0,5,4,0,3,10,2] [] [] t196938 = true := by
  dsimp only [t196938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206368_ok,t206369_ok,t206370_ok]
  decide +kernel
def t196937 : CertTree := (.branch false t206365 [(5,t206366),(7,t206367)])
theorem t196937_ok : checkTreeNode 12 85 14 [1,12,7,10,5,0,4,0,3,6,2] [] [] t196937 = true := by
  dsimp only [t196937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206365_ok,t206366_ok,t206367_ok]
  decide +kernel
def t196936 : CertTree := (.advance 3 5 t206364)
theorem t196936_ok : checkTreeNode 12 85 14 [1,6,0,9,5,12,4,0,3,8,2] [] [] t196936 = true := by
  dsimp only [t196936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206364_ok]
  decide +kernel
def t196935 : CertTree := (.advance 3 5 t206363)
theorem t196935_ok : checkTreeNode 12 85 14 [1,6,12,9,5,0,4,0,3,8,2] [] [] t196935 = true := by
  dsimp only [t196935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206363_ok]
  decide +kernel
def t196934 : CertTree := (.branch false t206360 [(5,t206361),(7,t206362)])
theorem t196934_ok : checkTreeNode 12 85 14 [1,6,9,12,5,0,4,0,3,8,2] [] [] t196934 = true := by
  dsimp only [t196934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206360_ok,t206361_ok,t206362_ok]
  decide +kernel
def t176982 : CertTree := (.advance 8 10 t196941)
theorem t176982_ok : checkTreeNode 12 85 13 [1,7,0,6,11,5,4,0,3,10,2] [] [] t176982 = true := by
  dsimp only [t176982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196941_ok]
  decide +kernel
def t176981 : CertTree := (.advance 8 10 t196940)
theorem t176981_ok : checkTreeNode 12 85 13 [1,7,11,6,0,5,4,0,3,10,2] [] [] t176981 = true := by
  dsimp only [t176981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196940_ok]
  decide +kernel
def t176980 : CertTree := (.advance 8 10 t196939)
theorem t176980_ok : checkTreeNode 12 85 13 [1,6,0,8,11,5,4,0,3,10,2] [] [] t176980 = true := by
  dsimp only [t176980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196939_ok]
  decide +kernel
def t176979 : CertTree := (.advance 8 10 t196938)
theorem t176979_ok : checkTreeNode 12 85 13 [1,6,11,8,0,5,4,0,3,10,2] [] [] t176979 = true := by
  dsimp only [t176979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196938_ok]
  decide +kernel
def t176978 : CertTree := (.conflictDup 6 8 8 11)
theorem t176978_ok : checkTreeNode 12 85 13 [1,6,0,8,10,5,4,12,3,11,2] [] [] t176978 = true := by
  decide +kernel
def t176977 : CertTree := (.conflictDup 0 3 4 7)
theorem t176977_ok : checkTreeNode 12 85 13 [1,6,12,8,10,5,4,0,3,11,2] [] [] t176977 = true := by
  decide +kernel
def t176976 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t176976_ok : checkTreeNode 12 85 13 [1,6,0,8,10,5,4,0,3,11,2] [12] [] t176976 = true := by
  decide +kernel
def t176975 : CertTree := (.conflictDup 4 6 7 9)
theorem t176975_ok : checkTreeNode 12 85 13 [1,0,7,0,5,10,4,12,3,6,2] [] [] t176975 = true := by
  decide +kernel
def t176974 : CertTree := (.conflictDup 2 4 4 7)
theorem t176974_ok : checkTreeNode 12 85 13 [1,0,7,12,5,10,4,0,3,6,2] [] [] t176974 = true := by
  decide +kernel
def t176973 : CertTree := (.conflictDup 1 3 4 7)
theorem t176973_ok : checkTreeNode 12 85 13 [1,12,7,0,5,10,4,0,3,6,2] [] [] t176973 = true := by
  decide +kernel
def t176972 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176972_ok : checkTreeNode 12 85 13 [1,0,7,0,5,10,4,0,3,6,2] [12] [] t176972 = true := by
  decide +kernel
def t176971 : CertTree := (.conflictDup 3 5 7 9)
theorem t176971_ok : checkTreeNode 12 85 13 [1,0,7,10,5,0,4,12,3,6,2] [] [] t176971 = true := by
  decide +kernel
def t176970 : CertTree := (.conflictDup 2 4 4 6)
theorem t176970_ok : checkTreeNode 12 85 13 [1,0,7,10,5,12,4,0,3,6,2] [] [] t176970 = true := by
  decide +kernel
def t176969 : CertTree := (.advance 0 2 t196937)
theorem t176969_ok : checkTreeNode 12 85 13 [1,12,7,10,5,0,4,0,3,6,2] [] [] t176969 = true := by
  dsimp only [t176969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196937_ok]
  decide +kernel
def t176968 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176968_ok : checkTreeNode 12 85 13 [1,0,7,10,5,0,4,0,3,6,2] [12] [] t176968 = true := by
  decide +kernel
def t176967 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t176967_ok : checkTreeNode 12 85 13 [1,6,0,9,5,0,4,12,3,8,2] [] [] t176967 = true := by
  decide +kernel
def t176966 : CertTree := (.advance 8 11 t196936)
theorem t176966_ok : checkTreeNode 12 85 13 [1,6,0,9,5,12,4,0,3,8,2] [] [] t176966 = true := by
  dsimp only [t176966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196936_ok]
  decide +kernel
def t176965 : CertTree := (.advance 8 11 t196935)
theorem t176965_ok : checkTreeNode 12 85 13 [1,6,12,9,5,0,4,0,3,8,2] [] [] t176965 = true := by
  dsimp only [t176965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196935_ok]
  decide +kernel
def t176964 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176964_ok : checkTreeNode 12 85 13 [1,6,0,9,5,0,4,0,3,8,2] [12] [] t176964 = true := by
  decide +kernel
def t176963 : CertTree := (.conflictDup 1 3 7 9)
theorem t176963_ok : checkTreeNode 12 85 13 [1,6,9,0,5,0,4,12,3,8,2] [] [] t176963 = true := by
  decide +kernel
def t176962 : CertTree := (.conflictDup 0 3 5 7)
theorem t176962_ok : checkTreeNode 12 85 13 [1,6,9,0,5,12,4,0,3,8,2] [] [] t176962 = true := by
  decide +kernel
def t176961 : CertTree := (.advance 8 11 t196934)
theorem t176961_ok : checkTreeNode 12 85 13 [1,6,9,12,5,0,4,0,3,8,2] [] [] t176961 = true := by
  dsimp only [t176961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196934_ok]
  decide +kernel
def t176960 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t176960_ok : checkTreeNode 12 85 13 [1,6,9,0,5,0,4,0,3,8,2] [12] [] t176960 = true := by
  decide +kernel
def t143833 : CertTree := (.conflictDup 6 8 8 11)
theorem t143833_ok : checkTreeNode 12 85 12 [1,7,0,6,0,5,4,11,3,10,2] [] [] t143833 = true := by
  decide +kernel
def t143832 : CertTree := (.advance 9 11 t176982)
theorem t143832_ok : checkTreeNode 12 85 12 [1,7,0,6,11,5,4,0,3,10,2] [] [] t143832 = true := by
  dsimp only [t143832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176982_ok]
  decide +kernel
def t143831 : CertTree := (.advance 9 11 t176981)
theorem t143831_ok : checkTreeNode 12 85 12 [1,7,11,6,0,5,4,0,3,10,2] [] [] t143831 = true := by
  dsimp only [t143831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176981_ok]
  decide +kernel
def t143830 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t143830_ok : checkTreeNode 12 85 12 [1,7,0,6,0,5,4,0,3,10,2] [11] [] t143830 = true := by
  decide +kernel
def t143829 : CertTree := (.conflictDup 2 4 8 11)
theorem t143829_ok : checkTreeNode 12 85 12 [1,7,10,6,0,5,4,0,3,11,2] [] [] t143829 = true := by
  decide +kernel
def t143828 : CertTree := (.conflictDup 0 3 6 9)
theorem t143828_ok : checkTreeNode 12 85 12 [1,7,10,6,0,5,4,11,3,0,2] [] [] t143828 = true := by
  decide +kernel
def t143827 : CertTree := (.conflictDup 2 4 4 6)
theorem t143827_ok : checkTreeNode 12 85 12 [1,7,10,6,11,5,4,0,3,0,2] [] [] t143827 = true := by
  decide +kernel
def t143826 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143826_ok : checkTreeNode 12 85 12 [1,7,10,6,0,5,4,0,3,0,2] [11] [] t143826 = true := by
  decide +kernel
def t143825 : CertTree := (.conflictDup 1 3 9 11)
theorem t143825_ok : checkTreeNode 12 85 12 [1,7,6,0,10,5,4,0,3,11,2] [] [] t143825 = true := by
  decide +kernel
def t143824 : CertTree := (.conflictDup 0 3 7 9)
theorem t143824_ok : checkTreeNode 12 85 12 [1,7,6,0,10,5,4,11,3,0,2] [] [] t143824 = true := by
  decide +kernel
def t143823 : CertTree := (.dual 5000 [(326,p 0x5cb524b96838b4184a0a),(435,p 0x5cb5244210)] [])
theorem t143823_ok : checkTreeNode 12 85 12 [1,7,6,11,10,5,4,0,3,0,2] [] [] t143823 = true := by
  decide +kernel
def t143822 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t143822_ok : checkTreeNode 12 85 12 [1,7,6,0,10,5,4,0,3,0,2] [11] [] t143822 = true := by
  decide +kernel
def t143821 : CertTree := (.conflictDup 4 6 9 11)
theorem t143821_ok : checkTreeNode 12 85 12 [1,6,0,10,8,5,4,0,3,11,2] [] [] t143821 = true := by
  decide +kernel
def t143820 : CertTree := (.conflictDup 3 5 6 9)
theorem t143820_ok : checkTreeNode 12 85 12 [1,6,0,10,8,5,4,11,3,0,2] [] [] t143820 = true := by
  decide +kernel
def t143819 : CertTree := (.conflictDup 1 3 4 7)
theorem t143819_ok : checkTreeNode 12 85 12 [1,6,11,10,8,5,4,0,3,0,2] [] [] t143819 = true := by
  decide +kernel
def t143818 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143818_ok : checkTreeNode 12 85 12 [1,6,0,10,8,5,4,0,3,0,2] [11] [] t143818 = true := by
  decide +kernel
def t143817 : CertTree := (.conflictDup 6 8 8 11)
theorem t143817_ok : checkTreeNode 12 85 12 [1,6,0,8,0,5,4,11,3,10,2] [] [] t143817 = true := by
  decide +kernel
def t143816 : CertTree := (.advance 9 11 t176980)
theorem t143816_ok : checkTreeNode 12 85 12 [1,6,0,8,11,5,4,0,3,10,2] [] [] t143816 = true := by
  dsimp only [t143816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176980_ok]
  decide +kernel
def t143815 : CertTree := (.advance 9 11 t176979)
theorem t143815_ok : checkTreeNode 12 85 12 [1,6,11,8,0,5,4,0,3,10,2] [] [] t143815 = true := by
  dsimp only [t143815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176979_ok]
  decide +kernel
def t143814 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t143814_ok : checkTreeNode 12 85 12 [1,6,0,8,0,5,4,0,3,10,2] [11] [] t143814 = true := by
  decide +kernel
def t143813 : CertTree := (.branch false t176976 [(2,t176977),(7,t176978)])
theorem t143813_ok : checkTreeNode 12 85 12 [1,6,0,8,10,5,4,0,3,11,2] [] [] t143813 = true := by
  dsimp only [t143813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176976_ok,t176977_ok,t176978_ok]
  decide +kernel
def t143812 : CertTree := (.conflictDup 3 5 6 9)
theorem t143812_ok : checkTreeNode 12 85 12 [1,6,0,8,10,5,4,11,3,0,2] [] [] t143812 = true := by
  decide +kernel
def t143811 : CertTree := (.conflictDup 2 4 4 7)
theorem t143811_ok : checkTreeNode 12 85 12 [1,6,11,8,10,5,4,0,3,0,2] [] [] t143811 = true := by
  decide +kernel
def t143810 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143810_ok : checkTreeNode 12 85 12 [1,6,0,8,10,5,4,0,3,0,2] [11] [] t143810 = true := by
  decide +kernel
def t143809 : CertTree := (.conflictDup 1 3 8 11)
theorem t143809_ok : checkTreeNode 12 85 12 [1,6,10,8,0,5,4,0,3,11,2] [] [] t143809 = true := by
  decide +kernel
def t143808 : CertTree := (.conflictDup 2 4 6 9)
theorem t143808_ok : checkTreeNode 12 85 12 [1,6,10,8,0,5,4,11,3,0,2] [] [] t143808 = true := by
  decide +kernel
def t143807 : CertTree := (.conflictDup 1 3 4 6)
theorem t143807_ok : checkTreeNode 12 85 12 [1,6,10,8,11,5,4,0,3,0,2] [] [] t143807 = true := by
  decide +kernel
def t143806 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143806_ok : checkTreeNode 12 85 12 [1,6,10,8,0,5,4,0,3,0,2] [11] [] t143806 = true := by
  decide +kernel
def t143805 : CertTree := (.conflictDup 1 3 8 10)
theorem t143805_ok : checkTreeNode 12 85 12 [1,6,8,10,0,5,4,0,3,11,2] [] [] t143805 = true := by
  decide +kernel
def t143804 : CertTree := (.conflictDup 1 3 7 9)
theorem t143804_ok : checkTreeNode 12 85 12 [1,6,8,10,0,5,4,11,3,0,2] [] [] t143804 = true := by
  decide +kernel
def t143803 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c),(1,p 0x172d4926420e)] [])
theorem t143803_ok : checkTreeNode 12 85 12 [1,6,8,10,11,5,4,0,3,0,2] [] [] t143803 = true := by
  decide +kernel
def t143802 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143802_ok : checkTreeNode 12 85 12 [1,6,8,10,0,5,4,0,3,0,2] [11] [] t143802 = true := by
  decide +kernel
def t143801 : CertTree := (.branch false t176972 [(1,t176973),(3,t176974),(7,t176975)])
theorem t143801_ok : checkTreeNode 12 85 12 [1,0,7,0,5,10,4,0,3,6,2] [] [] t143801 = true := by
  dsimp only [t143801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176972_ok,t176973_ok,t176974_ok,t176975_ok]
  decide +kernel
def t143800 : CertTree := (.branch false t176968 [(1,t176969),(5,t176970),(7,t176971)])
theorem t143800_ok : checkTreeNode 12 85 12 [1,0,7,10,5,0,4,0,3,6,2] [] [] t143800 = true := by
  dsimp only [t143800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176968_ok,t176969_ok,t176970_ok,t176971_ok]
  decide +kernel
def t143799 : CertTree := (.branch false t176964 [(2,t176965),(5,t176966),(7,t176967)])
theorem t143799_ok : checkTreeNode 12 85 12 [1,6,0,9,5,0,4,0,3,8,2] [] [] t143799 = true := by
  dsimp only [t143799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176964_ok,t176965_ok,t176966_ok,t176967_ok]
  decide +kernel
def t143798 : CertTree := (.branch false t176960 [(3,t176961),(5,t176962),(7,t176963)])
theorem t143798_ok : checkTreeNode 12 85 12 [1,6,9,0,5,0,4,0,3,8,2] [] [] t143798 = true := by
  dsimp only [t143798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176960_ok,t176961_ok,t176962_ok,t176963_ok]
  decide +kernel
def t104849 : CertTree := (.branch false t143830 [(2,t143831),(4,t143832),(7,t143833)])
theorem t104849_ok : checkTreeNode 12 85 11 [1,7,0,6,0,5,4,0,3,10,2] [] [] t104849 = true := by
  dsimp only [t104849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143830_ok,t143831_ok,t143832_ok,t143833_ok]
  decide +kernel
def t104848 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t104848_ok : checkTreeNode 12 85 11 [1,7,0,6,0,5,4,10,3,0,2] [] [] t104848 = true := by
  decide +kernel
def t104847 : CertTree := (.dual 10006 [(541,p 0xb96a4972d071683094144a083c718838c2),(270,p 0x2e5a924c941c420c2c418820c2)] [])
theorem t104847_ok : checkTreeNode 12 85 11 [1,7,0,6,10,5,4,0,3,0,2] [] [] t104847 = true := by
  decide +kernel
def t104846 : CertTree := (.branch false t143826 [(4,t143827),(7,t143828),(9,t143829)])
theorem t104846_ok : checkTreeNode 12 85 11 [1,7,10,6,0,5,4,0,3,0,2] [] [] t104846 = true := by
  dsimp only [t104846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143826_ok,t143827_ok,t143828_ok,t143829_ok]
  decide +kernel
def t104845 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t104845_ok : checkTreeNode 12 85 11 [1,7,0,6,0,5,4,0,3,0,2] [10] [] t104845 = true := by
  decide +kernel
def t104844 : CertTree := (.conflictDup 1 3 8 10)
theorem t104844_ok : checkTreeNode 12 85 11 [1,7,6,0,0,5,4,0,3,10,2] [] [] t104844 = true := by
  decide +kernel
def t104843 : CertTree := (.conflictDup 1 3 7 9)
theorem t104843_ok : checkTreeNode 12 85 11 [1,7,6,0,0,5,4,10,3,0,2] [] [] t104843 = true := by
  decide +kernel
def t104842 : CertTree := (.branch false t143822 [(3,t143823),(7,t143824),(9,t143825)])
theorem t104842_ok : checkTreeNode 12 85 11 [1,7,6,0,10,5,4,0,3,0,2] [] [] t104842 = true := by
  dsimp only [t104842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143822_ok,t143823_ok,t143824_ok,t143825_ok]
  decide +kernel
def t104841 : CertTree := (.dual 16 [(2,p 0x172d49264a0e21061e3148),(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a488420314a)] [])
theorem t104841_ok : checkTreeNode 12 85 11 [1,7,6,10,0,5,4,0,3,0,2] [] [] t104841 = true := by
  decide +kernel
def t104840 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t104840_ok : checkTreeNode 12 85 11 [1,7,6,0,0,5,4,0,3,0,2] [10] [] t104840 = true := by
  decide +kernel
def t104839 : CertTree := (.conflictDup 4 6 8 10)
theorem t104839_ok : checkTreeNode 12 85 11 [1,6,0,0,8,5,4,0,3,10,2] [] [] t104839 = true := by
  decide +kernel
def t104838 : CertTree := (.conflictDup 4 6 7 9)
theorem t104838_ok : checkTreeNode 12 85 11 [1,6,0,0,8,5,4,10,3,0,2] [] [] t104838 = true := by
  decide +kernel
def t104837 : CertTree := (.branch false t143818 [(2,t143819),(7,t143820),(9,t143821)])
theorem t104837_ok : checkTreeNode 12 85 11 [1,6,0,10,8,5,4,0,3,0,2] [] [] t104837 = true := by
  dsimp only [t104837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143818_ok,t143819_ok,t143820_ok,t143821_ok]
  decide +kernel
def t104836 : CertTree := (.conflictDup 0 3 4 7)
theorem t104836_ok : checkTreeNode 12 85 11 [1,6,10,0,8,5,4,0,3,0,2] [] [] t104836 = true := by
  decide +kernel
def t104835 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t104835_ok : checkTreeNode 12 85 11 [1,6,0,0,8,5,4,0,3,0,2] [10] [] t104835 = true := by
  decide +kernel
def t104834 : CertTree := (.branch false t143814 [(2,t143815),(4,t143816),(7,t143817)])
theorem t104834_ok : checkTreeNode 12 85 11 [1,6,0,8,0,5,4,0,3,10,2] [] [] t104834 = true := by
  dsimp only [t104834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143814_ok,t143815_ok,t143816_ok,t143817_ok]
  decide +kernel
def t104833 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t104833_ok : checkTreeNode 12 85 11 [1,6,0,8,0,5,4,10,3,0,2] [] [] t104833 = true := by
  decide +kernel
def t104832 : CertTree := (.branch false t143810 [(2,t143811),(7,t143812),(9,t143813)])
theorem t104832_ok : checkTreeNode 12 85 11 [1,6,0,8,10,5,4,0,3,0,2] [] [] t104832 = true := by
  dsimp only [t104832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143810_ok,t143811_ok,t143812_ok,t143813_ok]
  decide +kernel
def t104831 : CertTree := (.branch false t143806 [(4,t143807),(7,t143808),(9,t143809)])
theorem t104831_ok : checkTreeNode 12 85 11 [1,6,10,8,0,5,4,0,3,0,2] [] [] t104831 = true := by
  dsimp only [t104831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143806_ok,t143807_ok,t143808_ok,t143809_ok]
  decide +kernel
def t104830 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t104830_ok : checkTreeNode 12 85 11 [1,6,0,8,0,5,4,0,3,0,2] [10] [] t104830 = true := by
  decide +kernel
def t104829 : CertTree := (.conflictDup 0 3 8 11)
theorem t104829_ok : checkTreeNode 12 85 11 [1,6,8,0,0,5,4,0,3,10,2] [] [] t104829 = true := by
  decide +kernel
def t104828 : CertTree := (.conflictDup 1 3 6 8)
theorem t104828_ok : checkTreeNode 12 85 11 [1,6,8,0,0,5,4,10,3,0,2] [] [] t104828 = true := by
  decide +kernel
def t104827 : CertTree := (.conflictDup 0 3 4 6)
theorem t104827_ok : checkTreeNode 12 85 11 [1,6,8,0,10,5,4,0,3,0,2] [] [] t104827 = true := by
  decide +kernel
def t104826 : CertTree := (.branch false t143802 [(4,t143803),(7,t143804),(9,t143805)])
theorem t104826_ok : checkTreeNode 12 85 11 [1,6,8,10,0,5,4,0,3,0,2] [] [] t104826 = true := by
  dsimp only [t104826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143802_ok,t143803_ok,t143804_ok,t143805_ok]
  decide +kernel
def t104825 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t104825_ok : checkTreeNode 12 85 11 [1,6,8,0,0,5,4,0,3,0,2] [10] [] t104825 = true := by
  decide +kernel
def t104824 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t104824_ok : checkTreeNode 12 85 11 [1,0,0,7,5,0,4,10,3,6,2] [] [] t104824 = true := by
  decide +kernel
def t104823 : CertTree := (.dual 10 [(1,p 0xb9683894186922082),(2,p 0x38a1082)] [])
theorem t104823_ok : checkTreeNode 12 85 11 [1,0,0,7,5,10,4,0,3,6,2] [] [] t104823 = true := by
  decide +kernel
def t104822 : CertTree := (.dual 10000 [(556,p 0x2e5a0e44731439881cc3162882),(555,p 0x2e5a0e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t104822_ok : checkTreeNode 12 85 11 [1,0,10,7,5,0,4,0,3,6,2] [] [] t104822 = true := by
  decide +kernel
def t104821 : CertTree := (.conflictDup 0 2 8 11)
theorem t104821_ok : checkTreeNode 12 85 11 [1,10,0,7,5,0,4,0,3,6,2] [] [] t104821 = true := by
  decide +kernel
def t104820 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t104820_ok : checkTreeNode 12 85 11 [1,0,0,7,5,0,4,0,3,6,2] [10] [] t104820 = true := by
  decide +kernel
def t104819 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104819_ok : checkTreeNode 12 85 11 [1,0,7,0,5,0,4,10,3,6,2] [] [] t104819 = true := by
  decide +kernel
def t104818 : CertTree := (.advance 8 11 t143801)
theorem t104818_ok : checkTreeNode 12 85 11 [1,0,7,0,5,10,4,0,3,6,2] [] [] t104818 = true := by
  dsimp only [t104818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143801_ok]
  decide +kernel
def t104817 : CertTree := (.advance 8 11 t143800)
theorem t104817_ok : checkTreeNode 12 85 11 [1,0,7,10,5,0,4,0,3,6,2] [] [] t104817 = true := by
  dsimp only [t104817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143800_ok]
  decide +kernel
def t104816 : CertTree := (.conflictDup 0 2 8 11)
theorem t104816_ok : checkTreeNode 12 85 11 [1,10,7,0,5,0,4,0,3,6,2] [] [] t104816 = true := by
  decide +kernel
def t104815 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t104815_ok : checkTreeNode 12 85 11 [1,0,7,0,5,0,4,0,3,6,2] [10] [] t104815 = true := by
  decide +kernel
def t104814 : CertTree := (.advance 8 10 t143799)
theorem t104814_ok : checkTreeNode 12 85 11 [1,6,0,9,5,0,4,0,3,8,2] [] [] t104814 = true := by
  dsimp only [t104814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143799_ok]
  decide +kernel
def t104813 : CertTree := (.advance 8 10 t143798)
theorem t104813_ok : checkTreeNode 12 85 11 [1,6,9,0,5,0,4,0,3,8,2] [] [] t104813 = true := by
  dsimp only [t104813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143798_ok]
  decide +kernel
def t104812 : CertTree := (.conflictDup 5 7 9 11)
theorem t104812_ok : checkTreeNode 12 85 11 [1,6,0,9,5,8,4,0,3,10,2] [] [] t104812 = true := by
  decide +kernel
def t104811 : CertTree := (.conflictDup 4 6 7 9)
theorem t104811_ok : checkTreeNode 12 85 11 [1,6,0,9,5,8,4,10,3,0,2] [] [] t104811 = true := by
  decide +kernel
def t104810 : CertTree := (.conflictDup 0 3 4 7)
theorem t104810_ok : checkTreeNode 12 85 11 [1,6,10,9,5,8,4,0,3,0,2] [] [] t104810 = true := by
  decide +kernel
def t104809 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104809_ok : checkTreeNode 12 85 11 [1,6,0,9,5,8,4,0,3,0,2] [10] [] t104809 = true := by
  decide +kernel
def t104808 : CertTree := (.conflictDup 5 7 9 11)
theorem t104808_ok : checkTreeNode 12 85 11 [1,6,9,0,5,8,4,0,3,10,2] [] [] t104808 = true := by
  decide +kernel
def t104807 : CertTree := (.conflictDup 4 6 7 9)
theorem t104807_ok : checkTreeNode 12 85 11 [1,6,9,0,5,8,4,10,3,0,2] [] [] t104807 = true := by
  decide +kernel
def t104806 : CertTree := (.conflictDup 1 3 3 5)
theorem t104806_ok : checkTreeNode 12 85 11 [1,6,9,10,5,8,4,0,3,0,2] [] [] t104806 = true := by
  decide +kernel
def t104805 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104805_ok : checkTreeNode 12 85 11 [1,6,9,0,5,8,4,0,3,0,2] [10] [] t104805 = true := by
  decide +kernel
def t104804 : CertTree := (.conflictDup 6 8 8 11)
theorem t104804_ok : checkTreeNode 12 85 11 [1,6,0,8,5,0,4,10,3,9,2] [] [] t104804 = true := by
  decide +kernel
def t104803 : CertTree := (.conflictDup 5 7 8 11)
theorem t104803_ok : checkTreeNode 12 85 11 [1,6,0,8,5,10,4,0,3,9,2] [] [] t104803 = true := by
  decide +kernel
def t104802 : CertTree := (.dual 16 [(1,p 0x2e4a0e3c73143988),(1,p 0x2e4a0e3c73143188),(1,p 0x264a0e3c73143188)] [])
theorem t104802_ok : checkTreeNode 12 85 11 [1,6,10,8,5,0,4,0,3,9,2] [] [] t104802 = true := by
  decide +kernel
def t104801 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104801_ok : checkTreeNode 12 85 11 [1,6,0,8,5,0,4,0,3,9,2] [10] [] t104801 = true := by
  decide +kernel
def t67025 : CertTree := (.branch false t104845 [(2,t104846),(4,t104847),(7,t104848),(9,t104849)])
theorem t67025_ok : checkTreeNode 12 85 10 [1,7,0,6,0,5,4,0,3,0,2] [] [] t67025 = true := by
  dsimp only [t67025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104845_ok,t104846_ok,t104847_ok,t104848_ok,t104849_ok]
  decide +kernel
def t67024 : CertTree := (.branch false t104840 [(3,t104841),(4,t104842),(7,t104843),(9,t104844)])
theorem t67024_ok : checkTreeNode 12 85 10 [1,7,6,0,0,5,4,0,3,0,2] [] [] t67024 = true := by
  dsimp only [t67024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104840_ok,t104841_ok,t104842_ok,t104843_ok,t104844_ok]
  decide +kernel
def t67023 : CertTree := (.branch false t104835 [(2,t104836),(3,t104837),(7,t104838),(9,t104839)])
theorem t67023_ok : checkTreeNode 12 85 10 [1,6,0,0,8,5,4,0,3,0,2] [] [] t67023 = true := by
  dsimp only [t67023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104835_ok,t104836_ok,t104837_ok,t104838_ok,t104839_ok]
  decide +kernel
def t67022 : CertTree := (.branch false t104830 [(2,t104831),(4,t104832),(7,t104833),(9,t104834)])
theorem t67022_ok : checkTreeNode 12 85 10 [1,6,0,8,0,5,4,0,3,0,2] [] [] t67022 = true := by
  dsimp only [t67022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104830_ok,t104831_ok,t104832_ok,t104833_ok,t104834_ok]
  decide +kernel
def t67021 : CertTree := (.branch false t104825 [(3,t104826),(4,t104827),(7,t104828),(9,t104829)])
theorem t67021_ok : checkTreeNode 12 85 10 [1,6,8,0,0,5,4,0,3,0,2] [] [] t67021 = true := by
  dsimp only [t67021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104825_ok,t104826_ok,t104827_ok,t104828_ok,t104829_ok]
  decide +kernel
def t67020 : CertTree := (.branch false t104820 [(1,t104821),(2,t104822),(5,t104823),(7,t104824)])
theorem t67020_ok : checkTreeNode 12 85 10 [1,0,0,7,5,0,4,0,3,6,2] [] [] t67020 = true := by
  dsimp only [t67020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104820_ok,t104821_ok,t104822_ok,t104823_ok,t104824_ok]
  decide +kernel
def t67019 : CertTree := (.branch false t104815 [(1,t104816),(3,t104817),(5,t104818),(7,t104819)])
theorem t67019_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,4,0,3,6,2] [] [] t67019 = true := by
  dsimp only [t67019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104815_ok,t104816_ok,t104817_ok,t104818_ok,t104819_ok]
  decide +kernel
def t67018 : CertTree := (.conflictDup 3 5 9 11)
theorem t67018_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,4,0,3,9,2] [] [] t67018 = true := by
  decide +kernel
def t67017 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t67017_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,4,9,3,0,2] [] [] t67017 = true := by
  decide +kernel
def t67016 : CertTree := (.dual 33 [(1,p 0xb96a4972d0716830a4144a083c718838c2),(1,p 0xb96a4972d071683094144a083c718838c2),(3,p 0x5cb52418c6)] [])
theorem t67016_ok : checkTreeNode 12 85 10 [1,7,0,6,5,9,4,0,3,0,2] [] [] t67016 = true := by
  decide +kernel
def t67015 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t67015_ok : checkTreeNode 12 85 10 [1,7,9,6,5,0,4,0,3,0,2] [] [] t67015 = true := by
  decide +kernel
def t67014 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t67014_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,4,0,3,0,2] [9] [] t67014 = true := by
  decide +kernel
def t67013 : CertTree := (.conflictDup 0 3 8 11)
theorem t67013_ok : checkTreeNode 12 85 10 [1,7,6,0,5,0,4,0,3,9,2] [] [] t67013 = true := by
  decide +kernel
def t67012 : CertTree := (.conflictDup 1 3 6 8)
theorem t67012_ok : checkTreeNode 12 85 10 [1,7,6,0,5,0,4,9,3,0,2] [] [] t67012 = true := by
  decide +kernel
def t67011 : CertTree := (.conflictDup 1 3 5 7)
theorem t67011_ok : checkTreeNode 12 85 10 [1,7,6,0,5,9,4,0,3,0,2] [] [] t67011 = true := by
  decide +kernel
def t67010 : CertTree := (.conflictDup 0 3 3 5)
theorem t67010_ok : checkTreeNode 12 85 10 [1,7,6,9,5,0,4,0,3,0,2] [] [] t67010 = true := by
  decide +kernel
def t67009 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t67009_ok : checkTreeNode 12 85 10 [1,7,6,0,5,0,4,0,3,0,2] [9] [] t67009 = true := by
  decide +kernel
def t67008 : CertTree := (.conflictDup 6 8 8 11)
theorem t67008_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,4,9,3,8,2] [] [] t67008 = true := by
  decide +kernel
def t67007 : CertTree := (.conflictDup 5 7 8 11)
theorem t67007_ok : checkTreeNode 12 85 10 [1,6,0,0,5,9,4,0,3,8,2] [] [] t67007 = true := by
  decide +kernel
def t67006 : CertTree := (.advance 9 11 t104814)
theorem t67006_ok : checkTreeNode 12 85 10 [1,6,0,9,5,0,4,0,3,8,2] [] [] t67006 = true := by
  dsimp only [t67006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104814_ok]
  decide +kernel
def t67005 : CertTree := (.advance 9 11 t104813)
theorem t67005_ok : checkTreeNode 12 85 10 [1,6,9,0,5,0,4,0,3,8,2] [] [] t67005 = true := by
  dsimp only [t67005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104813_ok]
  decide +kernel
def t67004 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t67004_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,4,0,3,8,2] [9] [] t67004 = true := by
  decide +kernel
def t67003 : CertTree := (.conflictDup 5 7 8 10)
theorem t67003_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,4,0,3,9,2] [] [] t67003 = true := by
  decide +kernel
def t67002 : CertTree := (.conflictDup 5 7 7 9)
theorem t67002_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,4,9,3,0,2] [] [] t67002 = true := by
  decide +kernel
def t67001 : CertTree := (.branch false t104809 [(2,t104810),(7,t104811),(9,t104812)])
theorem t67001_ok : checkTreeNode 12 85 10 [1,6,0,9,5,8,4,0,3,0,2] [] [] t67001 = true := by
  dsimp only [t67001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104809_ok,t104810_ok,t104811_ok,t104812_ok]
  decide +kernel
def t67000 : CertTree := (.branch false t104805 [(3,t104806),(7,t104807),(9,t104808)])
theorem t67000_ok : checkTreeNode 12 85 10 [1,6,9,0,5,8,4,0,3,0,2] [] [] t67000 = true := by
  dsimp only [t67000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104805_ok,t104806_ok,t104807_ok,t104808_ok]
  decide +kernel
def t66999 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66999_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,4,0,3,0,2] [9] [] t66999 = true := by
  decide +kernel
def t66998 : CertTree := (.branch false t104801 [(2,t104802),(5,t104803),(7,t104804)])
theorem t66998_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,4,0,3,9,2] [] [] t66998 = true := by
  dsimp only [t66998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104801_ok,t104802_ok,t104803_ok,t104804_ok]
  decide +kernel
def t66997 : CertTree := (.conflictDup 3 5 6 8)
theorem t66997_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,4,9,3,0,2] [] [] t66997 = true := by
  decide +kernel
def t66996 : CertTree := (.conflictDup 3 5 5 7)
theorem t66996_ok : checkTreeNode 12 85 10 [1,6,0,8,5,9,4,0,3,0,2] [] [] t66996 = true := by
  decide +kernel
def t66995 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66995_ok : checkTreeNode 12 85 10 [1,6,9,8,5,0,4,0,3,0,2] [] [] t66995 = true := by
  decide +kernel
def t66994 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66994_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,4,0,3,0,2] [9] [] t66994 = true := by
  decide +kernel
def t66993 : CertTree := (.conflictDup 1 3 8 11)
theorem t66993_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,4,0,3,9,2] [] [] t66993 = true := by
  decide +kernel
def t66992 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t66992_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,4,9,3,0,2] [] [] t66992 = true := by
  decide +kernel
def t66991 : CertTree := (.conflictDup 1 3 4 6)
theorem t66991_ok : checkTreeNode 12 85 10 [1,6,8,0,5,9,4,0,3,0,2] [] [] t66991 = true := by
  decide +kernel
def t66990 : CertTree := (.conflictDup 1 3 3 5)
theorem t66990_ok : checkTreeNode 12 85 10 [1,6,8,9,5,0,4,0,3,0,2] [] [] t66990 = true := by
  decide +kernel
def t66989 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66989_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,4,0,3,0,2] [9] [] t66989 = true := by
  decide +kernel
def t36094 : CertTree := (.conflictDup 2 4 8 11)
theorem t36094_ok : checkTreeNode 12 85 9 [1,0,7,6,0,5,4,0,3,8,2] [] [] t36094 = true := by
  decide +kernel
def t36093 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394818a3162882),(1,p 0x2e5a922d481e314814a3122082),(2,p 0x172d4916a40f18a4122082),(3,p 0xb96a48d14a40e1882),(1,p 0x5a9414a50a1082)] [])
theorem t36093_ok : checkTreeNode 12 85 9 [1,0,7,6,0,5,4,8,3,0,2] [] [] t36093 = true := by
  decide +kernel
def t36092 : CertTree := (.conflictDup 2 4 4 6)
theorem t36092_ok : checkTreeNode 12 85 9 [1,0,7,6,8,5,4,0,3,0,2] [] [] t36092 = true := by
  decide +kernel
def t36091 : CertTree := (.conflictDup 0 2 5 7)
theorem t36091_ok : checkTreeNode 12 85 9 [1,8,7,6,0,5,4,0,3,0,2] [] [] t36091 = true := by
  decide +kernel
def t36090 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t36090_ok : checkTreeNode 12 85 9 [1,0,7,6,0,5,4,0,3,0,2] [8] [] t36090 = true := by
  decide +kernel
def t36089 : CertTree := (.advance 5 7 t67025)
theorem t36089_ok : checkTreeNode 12 85 9 [1,7,0,6,0,5,4,0,3,0,2] [] [] t36089 = true := by
  dsimp only [t36089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67025_ok]
  decide +kernel
def t36088 : CertTree := (.conflictDup 2 4 8 11)
theorem t36088_ok : checkTreeNode 12 85 9 [1,0,6,7,0,5,4,0,3,8,2] [] [] t36088 = true := by
  decide +kernel
def t36087 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394818a3162882),(1,p 0x2e5a922d481e314814a3122082),(2,p 0x172d4916a40f18a4122082),(3,p 0xb96a48d14a40e1882),(1,p 0x5a9414a50a1082)] [])
theorem t36087_ok : checkTreeNode 12 85 9 [1,0,6,7,0,5,4,8,3,0,2] [] [] t36087 = true := by
  decide +kernel
def t36086 : CertTree := (.conflictDup 2 4 4 6)
theorem t36086_ok : checkTreeNode 12 85 9 [1,0,6,7,8,5,4,0,3,0,2] [] [] t36086 = true := by
  decide +kernel
def t36085 : CertTree := (.conflictDup 0 2 5 7)
theorem t36085_ok : checkTreeNode 12 85 9 [1,8,6,7,0,5,4,0,3,0,2] [] [] t36085 = true := by
  decide +kernel
def t36084 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t36084_ok : checkTreeNode 12 85 9 [1,0,6,7,0,5,4,0,3,0,2] [8] [] t36084 = true := by
  decide +kernel
def t36083 : CertTree := (.advance 5 7 t67024)
theorem t36083_ok : checkTreeNode 12 85 9 [1,7,6,0,0,5,4,0,3,0,2] [] [] t36083 = true := by
  dsimp only [t36083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67024_ok]
  decide +kernel
def t36082 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t36082_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,4,0,3,8,2] [] [] t36082 = true := by
  decide +kernel
def t36081 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t36081_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,4,8,3,0,2] [] [] t36081 = true := by
  decide +kernel
def t36080 : CertTree := (.advance 5 7 t67023)
theorem t36080_ok : checkTreeNode 12 85 9 [1,6,0,0,8,5,4,0,3,0,2] [] [] t36080 = true := by
  dsimp only [t36080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67023_ok]
  decide +kernel
def t36079 : CertTree := (.advance 5 7 t67022)
theorem t36079_ok : checkTreeNode 12 85 9 [1,6,0,8,0,5,4,0,3,0,2] [] [] t36079 = true := by
  dsimp only [t36079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67022_ok]
  decide +kernel
def t36078 : CertTree := (.advance 5 7 t67021)
theorem t36078_ok : checkTreeNode 12 85 9 [1,6,8,0,0,5,4,0,3,0,2] [] [] t36078 = true := by
  dsimp only [t36078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67021_ok]
  decide +kernel
def t36077 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t36077_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,4,0,3,0,2] [8] [] t36077 = true := by
  decide +kernel
def t36076 : CertTree := (.advance 8 10 t67020)
theorem t36076_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,4,0,3,6,2] [] [] t36076 = true := by
  dsimp only [t36076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67020_ok]
  decide +kernel
def t36075 : CertTree := (.advance 8 10 t67019)
theorem t36075_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,4,0,3,6,2] [] [] t36075 = true := by
  dsimp only [t36075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67019_ok]
  decide +kernel
def t36074 : CertTree := (.conflictDup 6 8 8 11)
theorem t36074_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,4,8,3,7,2] [] [] t36074 = true := by
  decide +kernel
def t36073 : CertTree := (.conflictDup 5 7 8 11)
theorem t36073_ok : checkTreeNode 12 85 9 [1,0,0,6,5,8,4,0,3,7,2] [] [] t36073 = true := by
  decide +kernel
def t36072 : CertTree := (.dual 9999 [(333,p 0x2e5a0e44831439881cc3162882),(334,p 0x2e5a0e44731439881cc3162882),(333,p 0x2e5a0e447314398818c3162882),(333,p 0x890838f18c5122082)] [])
theorem t36072_ok : checkTreeNode 12 85 9 [1,0,8,6,5,0,4,0,3,7,2] [] [] t36072 = true := by
  decide +kernel
def t36071 : CertTree := (.conflictDup 0 2 9 11)
theorem t36071_ok : checkTreeNode 12 85 9 [1,8,0,6,5,0,4,0,3,7,2] [] [] t36071 = true := by
  decide +kernel
def t36070 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36070_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,4,0,3,7,2] [8] [] t36070 = true := by
  decide +kernel
def t36069 : CertTree := (.branch false t67014 [(2,t67015),(5,t67016),(7,t67017),(9,t67018)])
theorem t36069_ok : checkTreeNode 12 85 9 [1,7,0,6,5,0,4,0,3,0,2] [] [] t36069 = true := by
  dsimp only [t36069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67014_ok,t67015_ok,t67016_ok,t67017_ok,t67018_ok]
  decide +kernel
def t36068 : CertTree := (.conflictDup 6 8 8 11)
theorem t36068_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,4,8,3,7,2] [] [] t36068 = true := by
  decide +kernel
def t36067 : CertTree := (.conflictDup 5 7 8 11)
theorem t36067_ok : checkTreeNode 12 85 9 [1,0,6,0,5,8,4,0,3,7,2] [] [] t36067 = true := by
  decide +kernel
def t36066 : CertTree := (.dual 9999 [(333,p 0x2e5a0e44831439881cc3162882),(334,p 0x2e5a0e44731439881cc3162882),(333,p 0x2e5a0e447314398818c3162882),(333,p 0x890838f18c5122082)] [])
theorem t36066_ok : checkTreeNode 12 85 9 [1,0,6,8,5,0,4,0,3,7,2] [] [] t36066 = true := by
  decide +kernel
def t36065 : CertTree := (.conflictDup 0 2 9 11)
theorem t36065_ok : checkTreeNode 12 85 9 [1,8,6,0,5,0,4,0,3,7,2] [] [] t36065 = true := by
  decide +kernel
def t36064 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36064_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,4,0,3,7,2] [8] [] t36064 = true := by
  decide +kernel
def t36063 : CertTree := (.branch false t67009 [(3,t67010),(5,t67011),(7,t67012),(9,t67013)])
theorem t36063_ok : checkTreeNode 12 85 9 [1,7,6,0,5,0,4,0,3,0,2] [] [] t36063 = true := by
  dsimp only [t36063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67009_ok,t67010_ok,t67011_ok,t67012_ok,t67013_ok]
  decide +kernel
def t36062 : CertTree := (.branch false t67004 [(2,t67005),(3,t67006),(5,t67007),(7,t67008)])
theorem t36062_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,4,0,3,8,2] [] [] t36062 = true := by
  dsimp only [t36062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67004_ok,t67005_ok,t67006_ok,t67007_ok,t67008_ok]
  decide +kernel
def t36061 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cb92629134518828c2),(131,p 0x172d4916a40b51c992628f34518828c2),(307,p 0x172d4916a40b51c990628f34518828c2),(88,p 0x172d4916a40b51c990628f2c418820c2),(132,p 0x172d4916a40b51c990628d2c418820c2),(350,p 0x172d4916a40b51c88e628b2c418820c2),(132,p 0x172d4916a40b51c88e628b24318818c2)] [])
theorem t36061_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,4,8,3,0,2] [] [] t36061 = true := by
  decide +kernel
def t36060 : CertTree := (.branch false t66999 [(2,t67000),(3,t67001),(7,t67002),(9,t67003)])
theorem t36060_ok : checkTreeNode 12 85 9 [1,6,0,0,5,8,4,0,3,0,2] [] [] t36060 = true := by
  dsimp only [t36060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66999_ok,t67000_ok,t67001_ok,t67002_ok,t67003_ok]
  decide +kernel
def t36059 : CertTree := (.branch false t66994 [(2,t66995),(5,t66996),(7,t66997),(9,t66998)])
theorem t36059_ok : checkTreeNode 12 85 9 [1,6,0,8,5,0,4,0,3,0,2] [] [] t36059 = true := by
  dsimp only [t36059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66994_ok,t66995_ok,t66996_ok,t66997_ok,t66998_ok]
  decide +kernel
def t36058 : CertTree := (.branch false t66989 [(3,t66990),(5,t66991),(7,t66992),(9,t66993)])
theorem t36058_ok : checkTreeNode 12 85 9 [1,6,8,0,5,0,4,0,3,0,2] [] [] t36058 = true := by
  dsimp only [t36058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66989_ok,t66990_ok,t66991_ok,t66992_ok,t66993_ok]
  decide +kernel
def t36057 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t36057_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,4,0,3,0,2] [8] [] t36057 = true := by
  decide +kernel
def t18363 : CertTree := (.conflictDup 5 7 9 11)
theorem t18363_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,4,0,3,7,2] [] [] t18363 = true := by
  decide +kernel
def t18362 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t18362_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,4,7,3,0,2] [] [] t18362 = true := by
  decide +kernel
def t18361 : CertTree := (.dual 10003 [(199,p 0x172d492e5a0e2d0616828a41079e3882),(397,p 0x172d492e5a0e250612828841079e3882),(1060,p 0xb96a48842038a1082)] [])
theorem t18361_ok : checkTreeNode 12 85 8 [1,0,0,6,7,5,4,0,3,0,2] [] [] t18361 = true := by
  decide +kernel
def t18360 : CertTree := (.branch false t36090 [(1,t36091),(4,t36092),(7,t36093),(9,t36094)])
theorem t18360_ok : checkTreeNode 12 85 8 [1,0,7,6,0,5,4,0,3,0,2] [] [] t18360 = true := by
  dsimp only [t18360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36090_ok,t36091_ok,t36092_ok,t36093_ok,t36094_ok]
  decide +kernel
def t18359 : CertTree := (.advance 0 2 t36089)
theorem t18359_ok : checkTreeNode 12 85 8 [1,7,0,6,0,5,4,0,3,0,2] [] [] t18359 = true := by
  dsimp only [t18359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36089_ok]
  decide +kernel
def t18358 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t18358_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,4,0,3,0,2] [7] [] t18358 = true := by
  decide +kernel
def t18357 : CertTree := (.conflictDup 5 7 9 11)
theorem t18357_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,4,0,3,7,2] [] [] t18357 = true := by
  decide +kernel
def t18356 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t18356_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,4,7,3,0,2] [] [] t18356 = true := by
  decide +kernel
def t18355 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18355_ok : checkTreeNode 12 85 8 [1,0,6,0,7,5,4,0,3,0,2] [] [] t18355 = true := by
  decide +kernel
def t18354 : CertTree := (.branch false t36084 [(1,t36085),(4,t36086),(7,t36087),(9,t36088)])
theorem t18354_ok : checkTreeNode 12 85 8 [1,0,6,7,0,5,4,0,3,0,2] [] [] t18354 = true := by
  dsimp only [t18354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36084_ok,t36085_ok,t36086_ok,t36087_ok,t36088_ok]
  decide +kernel
def t18353 : CertTree := (.advance 0 2 t36083)
theorem t18353_ok : checkTreeNode 12 85 8 [1,7,6,0,0,5,4,0,3,0,2] [] [] t18353 = true := by
  dsimp only [t18353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36083_ok]
  decide +kernel
def t18352 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t18352_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,4,0,3,0,2] [7] [] t18352 = true := by
  decide +kernel
def t18351 : CertTree := (.branch false t36077 [(2,t36078),(3,t36079),(4,t36080),(7,t36081),(9,t36082)])
theorem t18351_ok : checkTreeNode 12 85 8 [1,6,0,0,0,5,4,0,3,0,2] [] [] t18351 = true := by
  dsimp only [t18351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36077_ok,t36078_ok,t36079_ok,t36080_ok,t36081_ok,t36082_ok]
  decide +kernel
def t18350 : CertTree := (.conflictDup 6 8 8 11)
theorem t18350_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,4,7,3,6,2] [] [] t18350 = true := by
  decide +kernel
def t18349 : CertTree := (.conflictDup 5 7 8 11)
theorem t18349_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,4,0,3,6,2] [] [] t18349 = true := by
  decide +kernel
def t18348 : CertTree := (.advance 9 11 t36076)
theorem t18348_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,4,0,3,6,2] [] [] t18348 = true := by
  dsimp only [t18348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36076_ok]
  decide +kernel
def t18347 : CertTree := (.advance 9 11 t36075)
theorem t18347_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,4,0,3,6,2] [] [] t18347 = true := by
  dsimp only [t18347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36075_ok]
  decide +kernel
def t18346 : CertTree := (.conflictDup 0 2 9 11)
theorem t18346_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,4,0,3,6,2] [] [] t18346 = true := by
  decide +kernel
def t18345 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t18345_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,4,0,3,6,2] [7] [] t18345 = true := by
  decide +kernel
def t18344 : CertTree := (.branch false t36070 [(1,t36071),(2,t36072),(5,t36073),(7,t36074)])
theorem t18344_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,4,0,3,7,2] [] [] t18344 = true := by
  dsimp only [t18344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36070_ok,t36071_ok,t36072_ok,t36073_ok,t36074_ok]
  decide +kernel
def t18343 : CertTree := (.conflictDup 3 5 6 8)
theorem t18343_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,4,7,3,0,2] [] [] t18343 = true := by
  decide +kernel
def t18342 : CertTree := (.conflictDup 3 5 5 7)
theorem t18342_ok : checkTreeNode 12 85 8 [1,0,0,6,5,7,4,0,3,0,2] [] [] t18342 = true := by
  decide +kernel
def t18341 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18341_ok : checkTreeNode 12 85 8 [1,0,7,6,5,0,4,0,3,0,2] [] [] t18341 = true := by
  decide +kernel
def t18340 : CertTree := (.advance 0 2 t36069)
theorem t18340_ok : checkTreeNode 12 85 8 [1,7,0,6,5,0,4,0,3,0,2] [] [] t18340 = true := by
  dsimp only [t18340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36069_ok]
  decide +kernel
def t18339 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t18339_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,4,0,3,0,2] [7] [] t18339 = true := by
  decide +kernel
def t18338 : CertTree := (.branch false t36064 [(1,t36065),(3,t36066),(5,t36067),(7,t36068)])
theorem t18338_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,4,0,3,7,2] [] [] t18338 = true := by
  dsimp only [t18338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36064_ok,t36065_ok,t36066_ok,t36067_ok,t36068_ok]
  decide +kernel
def t18337 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t18337_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,4,7,3,0,2] [] [] t18337 = true := by
  decide +kernel
def t18336 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18336_ok : checkTreeNode 12 85 8 [1,0,6,0,5,7,4,0,3,0,2] [] [] t18336 = true := by
  decide +kernel
def t18335 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18335_ok : checkTreeNode 12 85 8 [1,0,6,7,5,0,4,0,3,0,2] [] [] t18335 = true := by
  decide +kernel
def t18334 : CertTree := (.advance 0 2 t36063)
theorem t18334_ok : checkTreeNode 12 85 8 [1,7,6,0,5,0,4,0,3,0,2] [] [] t18334 = true := by
  dsimp only [t18334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36063_ok]
  decide +kernel
def t18333 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t18333_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,4,0,3,0,2] [7] [] t18333 = true := by
  decide +kernel
def t18332 : CertTree := (.branch false t36057 [(2,t36058),(3,t36059),(5,t36060),(7,t36061),(9,t36062)])
theorem t18332_ok : checkTreeNode 12 85 8 [1,6,0,0,5,0,4,0,3,0,2] [] [] t18332 = true := by
  dsimp only [t18332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36057_ok,t36058_ok,t36059_ok,t36060_ok,t36061_ok,t36062_ok]
  decide +kernel
def t8596 : CertTree := (.conflictDup 5 7 8 10)
theorem t8596_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,4,0,3,6,2] [] [] t8596 = true := by
  decide +kernel
def t8595 : CertTree := (.conflictDup 5 7 7 9)
theorem t8595_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,4,6,3,0,2] [] [] t8595 = true := by
  decide +kernel
def t8594 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8594_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,4,0,3,0,2] [] [] t8594 = true := by
  decide +kernel
def t8593 : CertTree := (.branch false t18358 [(1,t18359),(2,t18360),(4,t18361),(7,t18362),(9,t18363)])
theorem t8593_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,4,0,3,0,2] [] [] t8593 = true := by
  dsimp only [t8593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18358_ok,t18359_ok,t18360_ok,t18361_ok,t18362_ok,t18363_ok]
  decide +kernel
def t8592 : CertTree := (.branch false t18352 [(1,t18353),(3,t18354),(4,t18355),(7,t18356),(9,t18357)])
theorem t8592_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,4,0,3,0,2] [] [] t8592 = true := by
  dsimp only [t8592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18352_ok,t18353_ok,t18354_ok,t18355_ok,t18356_ok,t18357_ok]
  decide +kernel
def t8591 : CertTree := (.advance 0 2 t18351)
theorem t8591_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,4,0,3,0,2] [] [] t8591 = true := by
  dsimp only [t8591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18351_ok]
  decide +kernel
def t8590 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t8590_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,4,0,3,0,2] [6] [] t8590 = true := by
  decide +kernel
def t8589 : CertTree := (.branch false t18345 [(1,t18346),(2,t18347),(3,t18348),(5,t18349),(7,t18350)])
theorem t8589_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,4,0,3,6,2] [] [] t8589 = true := by
  dsimp only [t8589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18345_ok,t18346_ok,t18347_ok,t18348_ok,t18349_ok,t18350_ok]
  decide +kernel
def t8588 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t8588_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,4,6,3,0,2] [] [] t8588 = true := by
  decide +kernel
def t8587 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8587_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,4,0,3,0,2] [] [] t8587 = true := by
  decide +kernel
def t8586 : CertTree := (.branch false t18339 [(1,t18340),(2,t18341),(5,t18342),(7,t18343),(9,t18344)])
theorem t8586_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,4,0,3,0,2] [] [] t8586 = true := by
  dsimp only [t8586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18339_ok,t18340_ok,t18341_ok,t18342_ok,t18343_ok,t18344_ok]
  decide +kernel
def t8585 : CertTree := (.branch false t18333 [(1,t18334),(3,t18335),(5,t18336),(7,t18337),(9,t18338)])
theorem t8585_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,4,0,3,0,2] [] [] t8585 = true := by
  dsimp only [t8585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18333_ok,t18334_ok,t18335_ok,t18336_ok,t18337_ok,t18338_ok]
  decide +kernel
def t8584 : CertTree := (.advance 0 2 t18332)
theorem t8584_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,4,0,3,0,2] [] [] t8584 = true := by
  dsimp only [t8584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18332_ok]
  decide +kernel
def t8583 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t8583_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,4,0,3,0,2] [6] [] t8583 = true := by
  decide +kernel
def t3220 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3220_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,5,3,0,2] [] [] t3220 = true := by
  decide +kernel
def t3219 : CertTree := (.branch false t8590 [(1,t8591),(2,t8592),(3,t8593),(4,t8594),(7,t8595),(9,t8596)])
theorem t3219_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,4,0,3,0,2] [] [] t3219 = true := by
  dsimp only [t3219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8590_ok,t8591_ok,t8592_ok,t8593_ok,t8594_ok,t8595_ok,t8596_ok]
  decide +kernel
def t3218 : CertTree := (.branch false t8583 [(1,t8584),(2,t8585),(3,t8586),(5,t8587),(7,t8588),(9,t8589)])
theorem t3218_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,4,0,3,0,2] [] [] t3218 = true := by
  dsimp only [t3218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8583_ok,t8584_ok,t8585_ok,t8586_ok,t8587_ok,t8588_ok,t8589_ok]
  decide +kernel
end Pure12L85
