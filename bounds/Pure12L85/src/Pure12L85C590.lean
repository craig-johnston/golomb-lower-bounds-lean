import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209393 : CertTree := (.conflictDup 2 4 8 11)
theorem t209393_ok : checkTreeNode 12 85 16 [1,4,12,13,6,3,11,7,15,8,2] [] [] t209393 = true := by
  decide +kernel
def t209392 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209392_ok : checkTreeNode 12 85 16 [1,4,12,13,6,3,11,7,0,8,2] [15] [] t209392 = true := by
  decide +kernel
def t209391 : CertTree := (.conflictDup 0 3 8 11)
theorem t209391_ok : checkTreeNode 12 85 16 [1,4,15,7,6,3,14,11,8,10,2] [] [] t209391 = true := by
  decide +kernel
def t209390 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209390_ok : checkTreeNode 12 85 16 [1,4,0,7,6,3,14,11,8,10,2] [15] [] t209390 = true := by
  decide +kernel
def t205427 : CertTree := (.branch false t209392 [(8,t209393)])
theorem t205427_ok : checkTreeNode 12 85 15 [1,4,12,13,6,3,11,7,0,8,2] [] [] t205427 = true := by
  dsimp only [t205427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209392_ok,t209393_ok]
  decide +kernel
def t205426 : CertTree := (.conflictDup 4 7 7 9)
theorem t205426_ok : checkTreeNode 12 85 15 [1,4,0,7,6,3,14,12,11,8,2] [] [] t205426 = true := by
  decide +kernel
def t205425 : CertTree := (.conflictDup 2 4 8 11)
theorem t205425_ok : checkTreeNode 12 85 15 [1,4,14,7,6,3,0,12,11,8,2] [] [] t205425 = true := by
  decide +kernel
def t205424 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205424_ok : checkTreeNode 12 85 15 [1,4,0,7,6,3,0,12,11,8,2] [14] [] t205424 = true := by
  decide +kernel
def t205423 : CertTree := (.conflictDup 4 7 7 9)
theorem t205423_ok : checkTreeNode 12 85 15 [1,4,0,7,6,3,14,11,12,8,2] [] [] t205423 = true := by
  decide +kernel
def t205422 : CertTree := (.conflictDup 1 5 7 10)
theorem t205422_ok : checkTreeNode 12 85 15 [1,4,14,7,6,3,0,11,12,8,2] [] [] t205422 = true := by
  decide +kernel
def t205421 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205421_ok : checkTreeNode 12 85 15 [1,4,0,7,6,3,0,11,12,8,2] [14] [] t205421 = true := by
  decide +kernel
def t205420 : CertTree := (.branch false t209390 [(2,t209391)])
theorem t205420_ok : checkTreeNode 12 85 15 [1,4,0,7,6,3,14,11,8,10,2] [] [] t205420 = true := by
  dsimp only [t205420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209390_ok,t209391_ok]
  decide +kernel
def t205419 : CertTree := (.conflictDup 1 3 8 10)
theorem t205419_ok : checkTreeNode 12 85 15 [1,4,14,7,6,3,0,11,8,10,2] [] [] t205419 = true := by
  decide +kernel
def t205418 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205418_ok : checkTreeNode 12 85 15 [1,4,0,7,6,3,0,11,8,10,2] [14] [] t205418 = true := by
  decide +kernel
def t194969 : CertTree := (.conflictDup 3 5 7 9)
theorem t194969_ok : checkTreeNode 12 85 14 [1,4,0,13,6,3,11,12,7,8,2] [] [] t194969 = true := by
  decide +kernel
def t194968 : CertTree := (.conflictDup 1 3 8 11)
theorem t194968_ok : checkTreeNode 12 85 14 [1,4,13,0,6,3,11,12,7,8,2] [] [] t194968 = true := by
  decide +kernel
def t194967 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t194967_ok : checkTreeNode 12 85 14 [1,4,0,0,6,3,11,12,7,8,2] [13] [] t194967 = true := by
  decide +kernel
def t194966 : CertTree := (.conflictDup 4 7 7 9)
theorem t194966_ok : checkTreeNode 12 85 14 [1,4,0,12,6,3,11,13,7,8,2] [] [] t194966 = true := by
  decide +kernel
def t194965 : CertTree := (.conflictDup 1 3 8 11)
theorem t194965_ok : checkTreeNode 12 85 14 [1,4,13,12,6,3,11,0,7,8,2] [] [] t194965 = true := by
  decide +kernel
def t194964 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194964_ok : checkTreeNode 12 85 14 [1,4,0,12,6,3,11,0,7,8,2] [13] [] t194964 = true := by
  decide +kernel
def t194963 : CertTree := (.conflictDup 0 3 9 11)
theorem t194963_ok : checkTreeNode 12 85 14 [1,4,10,0,6,3,8,12,7,13,2] [] [] t194963 = true := by
  decide +kernel
def t194962 : CertTree := (.conflictDup 3 5 7 9)
theorem t194962_ok : checkTreeNode 12 85 14 [1,4,10,13,6,3,8,12,7,0,2] [] [] t194962 = true := by
  decide +kernel
def t194961 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t194961_ok : checkTreeNode 12 85 14 [1,4,10,0,6,3,8,12,7,0,2] [13] [] t194961 = true := by
  decide +kernel
def t194960 : CertTree := (.conflictDup 1 3 5 7)
theorem t194960_ok : checkTreeNode 12 85 14 [1,4,12,0,6,3,13,7,11,8,2] [] [] t194960 = true := by
  decide +kernel
def t194959 : CertTree := (.conflictDup 3 5 8 10)
theorem t194959_ok : checkTreeNode 12 85 14 [1,4,12,13,6,3,0,7,11,8,2] [] [] t194959 = true := by
  decide +kernel
def t194958 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194958_ok : checkTreeNode 12 85 14 [1,4,12,0,6,3,0,7,11,8,2] [13] [] t194958 = true := by
  decide +kernel
def t194957 : CertTree := (.conflictDup 5 8 8 10)
theorem t194957_ok : checkTreeNode 12 85 14 [1,4,12,0,6,3,11,7,13,8,2] [] [] t194957 = true := by
  decide +kernel
def t194956 : CertTree := (.advance 5 7 t205427)
theorem t194956_ok : checkTreeNode 12 85 14 [1,4,12,13,6,3,11,7,0,8,2] [] [] t194956 = true := by
  dsimp only [t194956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205427_ok]
  decide +kernel
def t194955 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194955_ok : checkTreeNode 12 85 14 [1,4,12,0,6,3,11,7,0,8,2] [13] [] t194955 = true := by
  decide +kernel
def t194954 : CertTree := (.conflictDup 4 7 8 10)
theorem t194954_ok : checkTreeNode 12 85 14 [1,4,0,11,6,3,12,7,13,8,2] [] [] t194954 = true := by
  decide +kernel
def t194953 : CertTree := (.conflictDup 1 4 4 8)
theorem t194953_ok : checkTreeNode 12 85 14 [1,4,13,11,6,3,12,7,0,8,2] [] [] t194953 = true := by
  decide +kernel
def t194952 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194952_ok : checkTreeNode 12 85 14 [1,4,0,11,6,3,12,7,0,8,2] [13] [] t194952 = true := by
  decide +kernel
def t194951 : CertTree := (.conflictDup 4 7 8 11)
theorem t194951_ok : checkTreeNode 12 85 14 [1,4,11,0,6,3,13,7,12,8,2] [] [] t194951 = true := by
  decide +kernel
def t194950 : CertTree := (.conflictDup 3 6 8 11)
theorem t194950_ok : checkTreeNode 12 85 14 [1,4,11,13,6,3,0,7,12,8,2] [] [] t194950 = true := by
  decide +kernel
def t194949 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194949_ok : checkTreeNode 12 85 14 [1,4,11,0,6,3,0,7,12,8,2] [13] [] t194949 = true := by
  decide +kernel
def t194948 : CertTree := (.conflictDup 2 4 8 11)
theorem t194948_ok : checkTreeNode 12 85 14 [1,4,11,12,6,3,0,7,13,8,2] [] [] t194948 = true := by
  decide +kernel
def t194947 : CertTree := (.conflictDup 2 4 5 8)
theorem t194947_ok : checkTreeNode 12 85 14 [1,4,11,12,6,3,13,7,0,8,2] [] [] t194947 = true := by
  decide +kernel
def t194946 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194946_ok : checkTreeNode 12 85 14 [1,4,11,12,6,3,0,7,0,8,2] [13] [] t194946 = true := by
  decide +kernel
def t194945 : CertTree := (.conflictDup 5 8 8 11)
theorem t194945_ok : checkTreeNode 12 85 14 [1,4,0,8,6,3,13,7,11,10,2] [] [] t194945 = true := by
  decide +kernel
def t194944 : CertTree := (.conflictDup 2 4 8 10)
theorem t194944_ok : checkTreeNode 12 85 14 [1,4,13,8,6,3,0,7,11,10,2] [] [] t194944 = true := by
  decide +kernel
def t194943 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194943_ok : checkTreeNode 12 85 14 [1,4,0,8,6,3,0,7,11,10,2] [13] [] t194943 = true := by
  decide +kernel
def t194942 : CertTree := (.branch false t205424 [(2,t205425),(6,t205426)])
theorem t194942_ok : checkTreeNode 12 85 14 [1,4,0,7,6,3,0,12,11,8,2] [] [] t194942 = true := by
  dsimp only [t194942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205424_ok,t205425_ok,t205426_ok]
  decide +kernel
def t194941 : CertTree := (.branch false t205421 [(2,t205422),(6,t205423)])
theorem t194941_ok : checkTreeNode 12 85 14 [1,4,0,7,6,3,0,11,12,8,2] [] [] t194941 = true := by
  dsimp only [t194941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205421_ok,t205422_ok,t205423_ok]
  decide +kernel
def t194940 : CertTree := (.branch false t205418 [(2,t205419),(6,t205420)])
theorem t194940_ok : checkTreeNode 12 85 14 [1,4,0,7,6,3,0,11,8,10,2] [] [] t194940 = true := by
  dsimp only [t194940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205418_ok,t205419_ok,t205420_ok]
  decide +kernel
def t173727 : CertTree := (.conflictDup 5 7 8 10)
theorem t173727_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,12,11,7,8,2] [] [] t173727 = true := by
  decide +kernel
def t173726 : CertTree := (.conflictDup 3 5 7 9)
theorem t173726_ok : checkTreeNode 12 85 13 [1,4,0,12,6,3,0,11,7,8,2] [] [] t173726 = true := by
  decide +kernel
def t173725 : CertTree := (.conflictDup 0 3 8 11)
theorem t173725_ok : checkTreeNode 12 85 13 [1,4,12,0,6,3,0,11,7,8,2] [] [] t173725 = true := by
  decide +kernel
def t173724 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173724_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,0,11,7,8,2] [12] [] t173724 = true := by
  decide +kernel
def t173723 : CertTree := (.branch false t194967 [(2,t194968),(3,t194969)])
theorem t173723_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,11,12,7,8,2] [] [] t173723 = true := by
  dsimp only [t173723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194967_ok,t194968_ok,t194969_ok]
  decide +kernel
def t173722 : CertTree := (.branch false t194964 [(2,t194965),(7,t194966)])
theorem t173722_ok : checkTreeNode 12 85 13 [1,4,0,12,6,3,11,0,7,8,2] [] [] t173722 = true := by
  dsimp only [t173722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194964_ok,t194965_ok,t194966_ok]
  decide +kernel
def t173721 : CertTree := (.conflictDup 0 3 8 11)
theorem t173721_ok : checkTreeNode 12 85 13 [1,4,12,0,6,3,11,0,7,8,2] [] [] t173721 = true := by
  decide +kernel
def t173720 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t173720_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,11,0,7,8,2] [12] [] t173720 = true := by
  decide +kernel
def t173719 : CertTree := (.conflictDup 6 8 8 11)
theorem t173719_ok : checkTreeNode 12 85 13 [1,4,0,10,6,3,12,8,7,11,2] [] [] t173719 = true := by
  decide +kernel
def t173718 : CertTree := (.conflictDup 2 5 7 11)
theorem t173718_ok : checkTreeNode 12 85 13 [1,4,12,10,6,3,0,8,7,11,2] [] [] t173718 = true := by
  decide +kernel
def t173717 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173717_ok : checkTreeNode 12 85 13 [1,4,0,10,6,3,0,8,7,11,2] [12] [] t173717 = true := by
  decide +kernel
def t173716 : CertTree := (.conflictDup 1 3 9 11)
theorem t173716_ok : checkTreeNode 12 85 13 [1,4,10,0,6,3,8,0,7,12,2] [] [] t173716 = true := by
  decide +kernel
def t173715 : CertTree := (.branch false t194961 [(3,t194962),(9,t194963)])
theorem t173715_ok : checkTreeNode 12 85 13 [1,4,10,0,6,3,8,12,7,0,2] [] [] t173715 = true := by
  dsimp only [t173715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194961_ok,t194962_ok,t194963_ok]
  decide +kernel
def t173714 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t173714_ok : checkTreeNode 12 85 13 [1,4,10,12,6,3,8,0,7,0,2] [] [] t173714 = true := by
  decide +kernel
def t173713 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t173713_ok : checkTreeNode 12 85 13 [1,4,10,0,6,3,8,0,7,0,2] [12] [] t173713 = true := by
  decide +kernel
def t173712 : CertTree := (.conflictDup 4 7 8 11)
theorem t173712_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,12,7,11,8,2] [] [] t173712 = true := by
  decide +kernel
def t173711 : CertTree := (.conflictDup 3 6 8 11)
theorem t173711_ok : checkTreeNode 12 85 13 [1,4,0,12,6,3,0,7,11,8,2] [] [] t173711 = true := by
  decide +kernel
def t173710 : CertTree := (.branch false t194958 [(3,t194959),(6,t194960)])
theorem t173710_ok : checkTreeNode 12 85 13 [1,4,12,0,6,3,0,7,11,8,2] [] [] t173710 = true := by
  dsimp only [t173710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194958_ok,t194959_ok,t194960_ok]
  decide +kernel
def t173709 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173709_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,0,7,11,8,2] [12] [] t173709 = true := by
  decide +kernel
def t173708 : CertTree := (.conflictDup 4 7 8 10)
theorem t173708_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,11,7,12,8,2] [] [] t173708 = true := by
  decide +kernel
def t173707 : CertTree := (.conflictDup 3 5 6 8)
theorem t173707_ok : checkTreeNode 12 85 13 [1,4,0,12,6,3,11,7,0,8,2] [] [] t173707 = true := by
  decide +kernel
def t173706 : CertTree := (.branch false t194955 [(3,t194956),(8,t194957)])
theorem t173706_ok : checkTreeNode 12 85 13 [1,4,12,0,6,3,11,7,0,8,2] [] [] t173706 = true := by
  dsimp only [t173706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194955_ok,t194956_ok,t194957_ok]
  decide +kernel
def t173705 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173705_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,11,7,0,8,2] [12] [] t173705 = true := by
  decide +kernel
def t173704 : CertTree := (.conflictDup 3 6 8 10)
theorem t173704_ok : checkTreeNode 12 85 13 [1,4,0,11,6,3,0,7,12,8,2] [] [] t173704 = true := by
  decide +kernel
def t173703 : CertTree := (.branch false t194952 [(2,t194953),(8,t194954)])
theorem t173703_ok : checkTreeNode 12 85 13 [1,4,0,11,6,3,12,7,0,8,2] [] [] t173703 = true := by
  dsimp only [t173703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194952_ok,t194953_ok,t194954_ok]
  decide +kernel
def t173702 : CertTree := (.conflictDup 0 3 3 5)
theorem t173702_ok : checkTreeNode 12 85 13 [1,4,12,11,6,3,0,7,0,8,2] [] [] t173702 = true := by
  decide +kernel
def t173701 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173701_ok : checkTreeNode 12 85 13 [1,4,0,11,6,3,0,7,0,8,2] [12] [] t173701 = true := by
  decide +kernel
def t173700 : CertTree := (.branch false t194949 [(3,t194950),(6,t194951)])
theorem t173700_ok : checkTreeNode 12 85 13 [1,4,11,0,6,3,0,7,12,8,2] [] [] t173700 = true := by
  dsimp only [t173700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194949_ok,t194950_ok,t194951_ok]
  decide +kernel
def t173699 : CertTree := (.conflictDup 1 3 5 7)
theorem t173699_ok : checkTreeNode 12 85 13 [1,4,11,0,6,3,12,7,0,8,2] [] [] t173699 = true := by
  decide +kernel
def t173698 : CertTree := (.branch false t194946 [(6,t194947),(8,t194948)])
theorem t173698_ok : checkTreeNode 12 85 13 [1,4,11,12,6,3,0,7,0,8,2] [] [] t173698 = true := by
  dsimp only [t173698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194946_ok,t194947_ok,t194948_ok]
  decide +kernel
def t173697 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173697_ok : checkTreeNode 12 85 13 [1,4,11,0,6,3,0,7,0,8,2] [12] [] t173697 = true := by
  decide +kernel
def t173696 : CertTree := (.branch false t194943 [(2,t194944),(6,t194945)])
theorem t173696_ok : checkTreeNode 12 85 13 [1,4,0,8,6,3,0,7,11,10,2] [] [] t173696 = true := by
  dsimp only [t173696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194943_ok,t194944_ok,t194945_ok]
  decide +kernel
def t173695 : CertTree := (.conflictDup 6 8 8 10)
theorem t173695_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,7,12,8,11,2] [] [] t173695 = true := by
  decide +kernel
def t173694 : CertTree := (.conflictDup 3 6 8 11)
theorem t173694_ok : checkTreeNode 12 85 13 [1,4,0,12,6,3,7,0,8,11,2] [] [] t173694 = true := by
  decide +kernel
def t173693 : CertTree := (.conflictDup 1 3 4 7)
theorem t173693_ok : checkTreeNode 12 85 13 [1,4,12,0,6,3,7,0,8,11,2] [] [] t173693 = true := by
  decide +kernel
def t173692 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t173692_ok : checkTreeNode 12 85 13 [1,4,0,0,6,3,7,0,8,11,2] [12] [] t173692 = true := by
  decide +kernel
def t173691 : CertTree := (.advance 3 5 t194942)
theorem t173691_ok : checkTreeNode 12 85 13 [1,4,0,7,6,3,0,12,11,8,2] [] [] t173691 = true := by
  dsimp only [t173691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194942_ok]
  decide +kernel
def t173690 : CertTree := (.conflictDup 4 7 8 11)
theorem t173690_ok : checkTreeNode 12 85 13 [1,4,0,7,6,3,12,0,11,8,2] [] [] t173690 = true := by
  decide +kernel
def t173689 : CertTree := (.conflictDup 2 4 8 10)
theorem t173689_ok : checkTreeNode 12 85 13 [1,4,12,7,6,3,0,0,11,8,2] [] [] t173689 = true := by
  decide +kernel
def t173688 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t173688_ok : checkTreeNode 12 85 13 [1,4,0,7,6,3,0,0,11,8,2] [12] [] t173688 = true := by
  decide +kernel
def t173687 : CertTree := (.advance 3 5 t194941)
theorem t173687_ok : checkTreeNode 12 85 13 [1,4,0,7,6,3,0,11,12,8,2] [] [] t173687 = true := by
  dsimp only [t173687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194941_ok]
  decide +kernel
def t173686 : CertTree := (.dual 9998 [(833,p 0xb96940949c4a4c34618830c2),(3334,p 0x4a52)] [])
theorem t173686_ok : checkTreeNode 12 85 13 [1,4,0,7,6,3,12,11,0,8,2] [] [] t173686 = true := by
  decide +kernel
def t173685 : CertTree := (.conflictDup 1 3 3 6)
theorem t173685_ok : checkTreeNode 12 85 13 [1,4,12,7,6,3,0,11,0,8,2] [] [] t173685 = true := by
  decide +kernel
def t173684 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173684_ok : checkTreeNode 12 85 13 [1,4,0,7,6,3,0,11,0,8,2] [12] [] t173684 = true := by
  decide +kernel
def t173683 : CertTree := (.advance 3 5 t194940)
theorem t173683_ok : checkTreeNode 12 85 13 [1,4,0,7,6,3,0,11,8,10,2] [] [] t173683 = true := by
  dsimp only [t173683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194940_ok]
  decide +kernel
def t139595 : CertTree := (.branch false t173724 [(2,t173725),(3,t173726),(6,t173727)])
theorem t139595_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,0,11,7,8,2] [] [] t139595 = true := by
  dsimp only [t139595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173724_ok,t173725_ok,t173726_ok,t173727_ok]
  decide +kernel
def t139594 : CertTree := (.branch false t173720 [(2,t173721),(3,t173722),(7,t173723)])
theorem t139594_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,11,0,7,8,2] [] [] t139594 = true := by
  dsimp only [t139594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173720_ok,t173721_ok,t173722_ok,t173723_ok]
  decide +kernel
def t139593 : CertTree := (.conflictDup 3 5 8 11)
theorem t139593_ok : checkTreeNode 12 85 12 [1,4,0,11,6,3,0,0,7,8,2] [] [] t139593 = true := by
  decide +kernel
def t139592 : CertTree := (.conflictDup 1 3 8 10)
theorem t139592_ok : checkTreeNode 12 85 12 [1,4,11,0,6,3,0,0,7,8,2] [] [] t139592 = true := by
  decide +kernel
def t139591 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t139591_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,0,0,7,8,2] [11] [] t139591 = true := by
  decide +kernel
def t139590 : CertTree := (.conflictDup 6 8 8 11)
theorem t139590_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,11,8,7,10,2] [] [] t139590 = true := by
  decide +kernel
def t139589 : CertTree := (.conflictDup 3 5 8 10)
theorem t139589_ok : checkTreeNode 12 85 12 [1,4,0,11,6,3,0,8,7,10,2] [] [] t139589 = true := by
  decide +kernel
def t139588 : CertTree := (.conflictDup 1 3 7 9)
theorem t139588_ok : checkTreeNode 12 85 12 [1,4,11,0,6,3,0,8,7,10,2] [] [] t139588 = true := by
  decide +kernel
def t139587 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139587_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,0,8,7,10,2] [11] [] t139587 = true := by
  decide +kernel
def t139586 : CertTree := (.branch false t173717 [(2,t173718),(6,t173719)])
theorem t139586_ok : checkTreeNode 12 85 12 [1,4,0,10,6,3,0,8,7,11,2] [] [] t139586 = true := by
  dsimp only [t139586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173717_ok,t173718_ok,t173719_ok]
  decide +kernel
def t139585 : CertTree := (.conflictDup 3 6 6 8)
theorem t139585_ok : checkTreeNode 12 85 12 [1,4,0,10,6,3,11,8,7,0,2] [] [] t139585 = true := by
  decide +kernel
def t139584 : CertTree := (.conflictDup 1 3 7 9)
theorem t139584_ok : checkTreeNode 12 85 12 [1,4,11,10,6,3,0,8,7,0,2] [] [] t139584 = true := by
  decide +kernel
def t139583 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t139583_ok : checkTreeNode 12 85 12 [1,4,0,10,6,3,0,8,7,0,2] [11] [] t139583 = true := by
  decide +kernel
def t139582 : CertTree := (.branch false t173713 [(3,t173714),(7,t173715),(9,t173716)])
theorem t139582_ok : checkTreeNode 12 85 12 [1,4,10,0,6,3,8,0,7,0,2] [] [] t139582 = true := by
  dsimp only [t139582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173713_ok,t173714_ok,t173715_ok,t173716_ok]
  decide +kernel
def t139581 : CertTree := (.conflictDup 5 7 9 11)
theorem t139581_ok : checkTreeNode 12 85 12 [1,4,0,8,6,3,10,0,7,11,2] [] [] t139581 = true := by
  decide +kernel
def t139580 : CertTree := (.dual 10005 [(417,p 0x2e5a922d4816a38b5185a8a3c718838c2),(1250,p 0x2e5a921c318818c2)] [])
theorem t139580_ok : checkTreeNode 12 85 12 [1,4,0,8,6,3,10,11,7,0,2] [] [] t139580 = true := by
  decide +kernel
def t139579 : CertTree := (.conflictDup 2 4 4 7)
theorem t139579_ok : checkTreeNode 12 85 12 [1,4,11,8,6,3,10,0,7,0,2] [] [] t139579 = true := by
  decide +kernel
def t139578 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139578_ok : checkTreeNode 12 85 12 [1,4,0,8,6,3,10,0,7,0,2] [11] [] t139578 = true := by
  decide +kernel
def t139577 : CertTree := (.conflictDup 0 3 9 11)
theorem t139577_ok : checkTreeNode 12 85 12 [1,4,8,0,6,3,0,10,7,11,2] [] [] t139577 = true := by
  decide +kernel
def t139576 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t139576_ok : checkTreeNode 12 85 12 [1,4,8,0,6,3,11,10,7,0,2] [] [] t139576 = true := by
  decide +kernel
def t139575 : CertTree := (.conflictDup 3 5 7 9)
theorem t139575_ok : checkTreeNode 12 85 12 [1,4,8,11,6,3,0,10,7,0,2] [] [] t139575 = true := by
  decide +kernel
def t139574 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139574_ok : checkTreeNode 12 85 12 [1,4,8,0,6,3,0,10,7,0,2] [11] [] t139574 = true := by
  decide +kernel
def t139573 : CertTree := (.branch false t173709 [(2,t173710),(3,t173711),(6,t173712)])
theorem t139573_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,0,7,11,8,2] [] [] t139573 = true := by
  dsimp only [t139573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173709_ok,t173710_ok,t173711_ok,t173712_ok]
  decide +kernel
def t139572 : CertTree := (.branch false t173705 [(2,t173706),(3,t173707),(8,t173708)])
theorem t139572_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,11,7,0,8,2] [] [] t139572 = true := by
  dsimp only [t139572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173705_ok,t173706_ok,t173707_ok,t173708_ok]
  decide +kernel
def t139571 : CertTree := (.branch false t173701 [(2,t173702),(6,t173703),(8,t173704)])
theorem t139571_ok : checkTreeNode 12 85 12 [1,4,0,11,6,3,0,7,0,8,2] [] [] t139571 = true := by
  dsimp only [t139571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173701_ok,t173702_ok,t173703_ok,t173704_ok]
  decide +kernel
def t139570 : CertTree := (.branch false t173697 [(3,t173698),(6,t173699),(8,t173700)])
theorem t139570_ok : checkTreeNode 12 85 12 [1,4,11,0,6,3,0,7,0,8,2] [] [] t139570 = true := by
  dsimp only [t139570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173697_ok,t173698_ok,t173699_ok,t173700_ok]
  decide +kernel
def t139569 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139569_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,0,7,0,8,2] [11] [] t139569 = true := by
  decide +kernel
def t139568 : CertTree := (.conflictDup 4 7 8 11)
theorem t139568_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,11,7,8,10,2] [] [] t139568 = true := by
  decide +kernel
def t139567 : CertTree := (.conflictDup 3 6 8 11)
theorem t139567_ok : checkTreeNode 12 85 12 [1,4,0,11,6,3,0,7,8,10,2] [] [] t139567 = true := by
  decide +kernel
def t139566 : CertTree := (.conflictDup 1 3 7 9)
theorem t139566_ok : checkTreeNode 12 85 12 [1,4,11,0,6,3,0,7,8,10,2] [] [] t139566 = true := by
  decide +kernel
def t139565 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139565_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,0,7,8,10,2] [11] [] t139565 = true := by
  decide +kernel
def t139564 : CertTree := (.conflictDup 3 6 8 10)
theorem t139564_ok : checkTreeNode 12 85 12 [1,4,0,10,6,3,0,7,8,11,2] [] [] t139564 = true := by
  decide +kernel
def t139563 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t139563_ok : checkTreeNode 12 85 12 [1,4,0,10,6,3,11,7,8,0,2] [] [] t139563 = true := by
  decide +kernel
def t139562 : CertTree := (.conflictDup 1 3 7 9)
theorem t139562_ok : checkTreeNode 12 85 12 [1,4,11,10,6,3,0,7,8,0,2] [] [] t139562 = true := by
  decide +kernel
def t139561 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t139561_ok : checkTreeNode 12 85 12 [1,4,0,10,6,3,0,7,8,0,2] [11] [] t139561 = true := by
  decide +kernel
def t139560 : CertTree := (.advance 9 11 t173696)
theorem t139560_ok : checkTreeNode 12 85 12 [1,4,0,8,6,3,0,7,11,10,2] [] [] t139560 = true := by
  dsimp only [t139560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173696_ok]
  decide +kernel
def t139559 : CertTree := (.conflictDup 3 5 5 7)
theorem t139559_ok : checkTreeNode 12 85 12 [1,4,0,8,6,3,11,7,0,10,2] [] [] t139559 = true := by
  decide +kernel
def t139558 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t139558_ok : checkTreeNode 12 85 12 [1,4,11,8,6,3,0,7,0,10,2] [] [] t139558 = true := by
  decide +kernel
def t139557 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139557_ok : checkTreeNode 12 85 12 [1,4,0,8,6,3,0,7,0,10,2] [11] [] t139557 = true := by
  decide +kernel
def t139556 : CertTree := (.conflictDup 0 3 9 11)
theorem t139556_ok : checkTreeNode 12 85 12 [1,4,8,0,6,3,0,7,10,11,2] [] [] t139556 = true := by
  decide +kernel
def t139555 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t139555_ok : checkTreeNode 12 85 12 [1,4,8,0,6,3,11,7,10,0,2] [] [] t139555 = true := by
  decide +kernel
def t139554 : CertTree := (.conflictDup 3 5 7 9)
theorem t139554_ok : checkTreeNode 12 85 12 [1,4,8,11,6,3,0,7,10,0,2] [] [] t139554 = true := by
  decide +kernel
def t139553 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139553_ok : checkTreeNode 12 85 12 [1,4,8,0,6,3,0,7,10,0,2] [11] [] t139553 = true := by
  decide +kernel
def t139552 : CertTree := (.branch false t173692 [(2,t173693),(3,t173694),(7,t173695)])
theorem t139552_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,7,0,8,11,2] [] [] t139552 = true := by
  dsimp only [t139552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173692_ok,t173693_ok,t173694_ok,t173695_ok]
  decide +kernel
def t139551 : CertTree := (.dual 10006 [(417,p 0xb96a48b5205a8e2d4616a2933c718838c2),(1250,p 0xb96a48b1c318818c2)] [])
theorem t139551_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,7,11,8,0,2] [] [] t139551 = true := by
  decide +kernel
def t139550 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t139550_ok : checkTreeNode 12 85 12 [1,4,0,11,6,3,7,0,8,0,2] [] [] t139550 = true := by
  decide +kernel
def t139549 : CertTree := (.conflictDup 0 3 4 7)
theorem t139549_ok : checkTreeNode 12 85 12 [1,4,11,0,6,3,7,0,8,0,2] [] [] t139549 = true := by
  decide +kernel
def t139548 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t139548_ok : checkTreeNode 12 85 12 [1,4,0,0,6,3,7,0,8,0,2] [11] [] t139548 = true := by
  decide +kernel
def t139547 : CertTree := (.branch false t173688 [(2,t173689),(6,t173690),(7,t173691)])
theorem t139547_ok : checkTreeNode 12 85 12 [1,4,0,7,6,3,0,0,11,8,2] [] [] t139547 = true := by
  dsimp only [t139547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173688_ok,t173689_ok,t173690_ok,t173691_ok]
  decide +kernel
def t139546 : CertTree := (.branch false t173684 [(2,t173685),(6,t173686),(8,t173687)])
theorem t139546_ok : checkTreeNode 12 85 12 [1,4,0,7,6,3,0,11,0,8,2] [] [] t139546 = true := by
  dsimp only [t139546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173684_ok,t173685_ok,t173686_ok,t173687_ok]
  decide +kernel
def t139545 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t139545_ok : checkTreeNode 12 85 12 [1,4,0,7,6,3,11,0,0,8,2] [] [] t139545 = true := by
  decide +kernel
def t139544 : CertTree := (.conflictDup 0 3 3 6)
theorem t139544_ok : checkTreeNode 12 85 12 [1,4,11,7,6,3,0,0,0,8,2] [] [] t139544 = true := by
  decide +kernel
def t139543 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t139543_ok : checkTreeNode 12 85 12 [1,4,0,7,6,3,0,0,0,8,2] [11] [] t139543 = true := by
  decide +kernel
def t139542 : CertTree := (.advance 9 11 t173683)
theorem t139542_ok : checkTreeNode 12 85 12 [1,4,0,7,6,3,0,11,8,10,2] [] [] t139542 = true := by
  dsimp only [t139542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173683_ok]
  decide +kernel
def t139541 : CertTree := (.conflictDup 4 7 8 11)
theorem t139541_ok : checkTreeNode 12 85 12 [1,4,0,7,6,3,11,0,8,10,2] [] [] t139541 = true := by
  decide +kernel
def t139540 : CertTree := (.conflictDup 2 4 8 10)
theorem t139540_ok : checkTreeNode 12 85 12 [1,4,11,7,6,3,0,0,8,10,2] [] [] t139540 = true := by
  decide +kernel
def t139539 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t139539_ok : checkTreeNode 12 85 12 [1,4,0,7,6,3,0,0,8,10,2] [11] [] t139539 = true := by
  decide +kernel
def t100841 : CertTree := (.branch false t139591 [(2,t139592),(3,t139593),(6,t139594),(7,t139595)])
theorem t100841_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,0,0,7,8,2] [] [] t100841 = true := by
  dsimp only [t100841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139591_ok,t139592_ok,t139593_ok,t139594_ok,t139595_ok]
  decide +kernel
def t100840 : CertTree := (.branch false t139587 [(2,t139588),(3,t139589),(6,t139590)])
theorem t100840_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,0,8,7,10,2] [] [] t100840 = true := by
  dsimp only [t100840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139587_ok,t139588_ok,t139589_ok,t139590_ok]
  decide +kernel
def t100839 : CertTree := (.dual 10000 [(333,p 0x5cb5245a902d4716a31134618830c2),(1334,p 0x172d4914a40d24318818c2)] [])
theorem t100839_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,10,8,7,0,2] [] [] t100839 = true := by
  decide +kernel
def t100838 : CertTree := (.branch false t139583 [(2,t139584),(6,t139585),(9,t139586)])
theorem t100838_ok : checkTreeNode 12 85 11 [1,4,0,10,6,3,0,8,7,0,2] [] [] t100838 = true := by
  dsimp only [t100838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139583_ok,t139584_ok,t139585_ok,t139586_ok]
  decide +kernel
def t100837 : CertTree := (.conflictDup 0 3 7 9)
theorem t100837_ok : checkTreeNode 12 85 11 [1,4,10,0,6,3,0,8,7,0,2] [] [] t100837 = true := by
  decide +kernel
def t100836 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100836_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,0,8,7,0,2] [10] [] t100836 = true := by
  decide +kernel
def t100835 : CertTree := (.conflictDup 4 7 8 10)
theorem t100835_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,8,0,7,10,2] [] [] t100835 = true := by
  decide +kernel
def t100834 : CertTree := (.conflictDup 4 7 7 9)
theorem t100834_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,8,10,7,0,2] [] [] t100834 = true := by
  decide +kernel
def t100833 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t100833_ok : checkTreeNode 12 85 11 [1,4,0,10,6,3,8,0,7,0,2] [] [] t100833 = true := by
  decide +kernel
def t100832 : CertTree := (.advance 5 7 t139582)
theorem t100832_ok : checkTreeNode 12 85 11 [1,4,10,0,6,3,8,0,7,0,2] [] [] t100832 = true := by
  dsimp only [t100832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139582_ok]
  decide +kernel
def t100831 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t100831_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,8,0,7,0,2] [10] [] t100831 = true := by
  decide +kernel
def t100830 : CertTree := (.conflictDup 3 6 8 10)
theorem t100830_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,0,0,7,10,2] [] [] t100830 = true := by
  decide +kernel
def t100829 : CertTree := (.conflictDup 3 6 7 9)
theorem t100829_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,0,10,7,0,2] [] [] t100829 = true := by
  decide +kernel
def t100828 : CertTree := (.branch false t139578 [(2,t139579),(7,t139580),(9,t139581)])
theorem t100828_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,10,0,7,0,2] [] [] t100828 = true := by
  dsimp only [t100828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139578_ok,t139579_ok,t139580_ok,t139581_ok]
  decide +kernel
def t100827 : CertTree := (.conflictDup 1 3 3 5)
theorem t100827_ok : checkTreeNode 12 85 11 [1,4,10,8,6,3,0,0,7,0,2] [] [] t100827 = true := by
  decide +kernel
def t100826 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t100826_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,0,0,7,0,2] [10] [] t100826 = true := by
  decide +kernel
def t100825 : CertTree := (.conflictDup 1 3 9 11)
theorem t100825_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,0,0,7,10,2] [] [] t100825 = true := by
  decide +kernel
def t100824 : CertTree := (.branch false t139574 [(3,t139575),(6,t139576),(9,t139577)])
theorem t100824_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,0,10,7,0,2] [] [] t100824 = true := by
  dsimp only [t100824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139574_ok,t139575_ok,t139576_ok,t139577_ok]
  decide +kernel
def t100823 : CertTree := (.conflictDup 0 3 5 7)
theorem t100823_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,10,0,7,0,2] [] [] t100823 = true := by
  decide +kernel
def t100822 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t100822_ok : checkTreeNode 12 85 11 [1,4,8,10,6,3,0,0,7,0,2] [] [] t100822 = true := by
  decide +kernel
def t100821 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100821_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,0,0,7,0,2] [10] [] t100821 = true := by
  decide +kernel
def t100820 : CertTree := (.branch false t139569 [(2,t139570),(3,t139571),(6,t139572),(8,t139573)])
theorem t100820_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,0,7,0,8,2] [] [] t100820 = true := by
  dsimp only [t100820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139569_ok,t139570_ok,t139571_ok,t139572_ok,t139573_ok]
  decide +kernel
def t100819 : CertTree := (.branch false t139565 [(2,t139566),(3,t139567),(6,t139568)])
theorem t100819_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,0,7,8,10,2] [] [] t100819 = true := by
  dsimp only [t100819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139565_ok,t139566_ok,t139567_ok,t139568_ok]
  decide +kernel
def t100818 : CertTree := (.dual 10002 [(278,p 0xb96a48b5205a8e2d4616a2933c618830c2),(555,p 0x172d4916a40d2c418820c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t100818_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,10,7,8,0,2] [] [] t100818 = true := by
  decide +kernel
def t100817 : CertTree := (.branch false t139561 [(2,t139562),(6,t139563),(9,t139564)])
theorem t100817_ok : checkTreeNode 12 85 11 [1,4,0,10,6,3,0,7,8,0,2] [] [] t100817 = true := by
  dsimp only [t100817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139561_ok,t139562_ok,t139563_ok,t139564_ok]
  decide +kernel
def t100816 : CertTree := (.conflictDup 0 3 7 9)
theorem t100816_ok : checkTreeNode 12 85 11 [1,4,10,0,6,3,0,7,8,0,2] [] [] t100816 = true := by
  decide +kernel
def t100815 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100815_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,0,7,8,0,2] [10] [] t100815 = true := by
  decide +kernel
def t100814 : CertTree := (.branch false t139557 [(2,t139558),(6,t139559),(8,t139560)])
theorem t100814_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,0,7,0,10,2] [] [] t100814 = true := by
  dsimp only [t100814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139557_ok,t139558_ok,t139559_ok,t139560_ok]
  decide +kernel
def t100813 : CertTree := (.conflictDup 3 6 7 9)
theorem t100813_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,0,7,10,0,2] [] [] t100813 = true := by
  decide +kernel
def t100812 : CertTree := (.conflictDup 3 6 6 8)
theorem t100812_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,10,7,0,0,2] [] [] t100812 = true := by
  decide +kernel
def t100811 : CertTree := (.conflictDup 1 3 3 5)
theorem t100811_ok : checkTreeNode 12 85 11 [1,4,10,8,6,3,0,7,0,0,2] [] [] t100811 = true := by
  decide +kernel
def t100810 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t100810_ok : checkTreeNode 12 85 11 [1,4,0,8,6,3,0,7,0,0,2] [10] [] t100810 = true := by
  decide +kernel
def t100809 : CertTree := (.conflictDup 1 3 9 11)
theorem t100809_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,0,7,0,10,2] [] [] t100809 = true := by
  decide +kernel
def t100808 : CertTree := (.branch false t139553 [(3,t139554),(6,t139555),(9,t139556)])
theorem t100808_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,0,7,10,0,2] [] [] t100808 = true := by
  dsimp only [t100808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139553_ok,t139554_ok,t139555_ok,t139556_ok]
  decide +kernel
def t100807 : CertTree := (.conflictDup 0 3 5 7)
theorem t100807_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,10,7,0,0,2] [] [] t100807 = true := by
  decide +kernel
def t100806 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t100806_ok : checkTreeNode 12 85 11 [1,4,8,10,6,3,0,7,0,0,2] [] [] t100806 = true := by
  decide +kernel
def t100805 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t100805_ok : checkTreeNode 12 85 11 [1,4,8,0,6,3,0,7,0,0,2] [10] [] t100805 = true := by
  decide +kernel
def t100804 : CertTree := (.branch false t139548 [(2,t139549),(3,t139550),(7,t139551),(9,t139552)])
theorem t100804_ok : checkTreeNode 12 85 11 [1,4,0,0,6,3,7,0,8,0,2] [] [] t100804 = true := by
  dsimp only [t100804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139548_ok,t139549_ok,t139550_ok,t139551_ok,t139552_ok]
  decide +kernel
def t100803 : CertTree := (.branch false t139543 [(2,t139544),(6,t139545),(7,t139546),(8,t139547)])
theorem t100803_ok : checkTreeNode 12 85 11 [1,4,0,7,6,3,0,0,0,8,2] [] [] t100803 = true := by
  dsimp only [t100803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139543_ok,t139544_ok,t139545_ok,t139546_ok,t139547_ok]
  decide +kernel
def t100802 : CertTree := (.branch false t139539 [(2,t139540),(6,t139541),(7,t139542)])
theorem t100802_ok : checkTreeNode 12 85 11 [1,4,0,7,6,3,0,0,8,10,2] [] [] t100802 = true := by
  dsimp only [t100802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139539_ok,t139540_ok,t139541_ok,t139542_ok]
  decide +kernel
def t100801 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t100801_ok : checkTreeNode 12 85 11 [1,4,0,7,6,3,0,10,8,0,2] [] [] t100801 = true := by
  decide +kernel
def t100800 : CertTree := (.conflictDup 3 5 5 7)
theorem t100800_ok : checkTreeNode 12 85 11 [1,4,0,7,6,3,10,0,8,0,2] [] [] t100800 = true := by
  decide +kernel
def t100799 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t100799_ok : checkTreeNode 12 85 11 [1,4,10,7,6,3,0,0,8,0,2] [] [] t100799 = true := by
  decide +kernel
def t100798 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t100798_ok : checkTreeNode 12 85 11 [1,4,0,7,6,3,0,0,8,0,2] [10] [] t100798 = true := by
  decide +kernel
def t62914 : CertTree := (.advance 9 11 t100841)
theorem t62914_ok : checkTreeNode 12 85 10 [1,4,0,0,6,3,0,0,7,8,2] [] [] t62914 = true := by
  dsimp only [t62914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100841_ok]
  decide +kernel
def t62913 : CertTree := (.branch false t100836 [(2,t100837),(3,t100838),(6,t100839),(9,t100840)])
theorem t62913_ok : checkTreeNode 12 85 10 [1,4,0,0,6,3,0,8,7,0,2] [] [] t62913 = true := by
  dsimp only [t62913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100836_ok,t100837_ok,t100838_ok,t100839_ok,t100840_ok]
  decide +kernel
def t62912 : CertTree := (.branch false t100831 [(2,t100832),(3,t100833),(7,t100834),(9,t100835)])
theorem t62912_ok : checkTreeNode 12 85 10 [1,4,0,0,6,3,8,0,7,0,2] [] [] t62912 = true := by
  dsimp only [t62912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100831_ok,t100832_ok,t100833_ok,t100834_ok,t100835_ok]
  decide +kernel
def t62911 : CertTree := (.branch false t100826 [(2,t100827),(6,t100828),(7,t100829),(9,t100830)])
theorem t62911_ok : checkTreeNode 12 85 10 [1,4,0,8,6,3,0,0,7,0,2] [] [] t62911 = true := by
  dsimp only [t62911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100826_ok,t100827_ok,t100828_ok,t100829_ok,t100830_ok]
  decide +kernel
def t62910 : CertTree := (.branch false t100821 [(3,t100822),(6,t100823),(7,t100824),(9,t100825)])
theorem t62910_ok : checkTreeNode 12 85 10 [1,4,8,0,6,3,0,0,7,0,2] [] [] t62910 = true := by
  dsimp only [t62910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100821_ok,t100822_ok,t100823_ok,t100824_ok,t100825_ok]
  decide +kernel
def t62909 : CertTree := (.advance 9 11 t100820)
theorem t62909_ok : checkTreeNode 12 85 10 [1,4,0,0,6,3,0,7,0,8,2] [] [] t62909 = true := by
  dsimp only [t62909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100820_ok]
  decide +kernel
def t62908 : CertTree := (.branch false t100815 [(2,t100816),(3,t100817),(6,t100818),(9,t100819)])
theorem t62908_ok : checkTreeNode 12 85 10 [1,4,0,0,6,3,0,7,8,0,2] [] [] t62908 = true := by
  dsimp only [t62908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100815_ok,t100816_ok,t100817_ok,t100818_ok,t100819_ok]
  decide +kernel
def t62907 : CertTree := (.branch false t100810 [(2,t100811),(6,t100812),(8,t100813),(9,t100814)])
theorem t62907_ok : checkTreeNode 12 85 10 [1,4,0,8,6,3,0,7,0,0,2] [] [] t62907 = true := by
  dsimp only [t62907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100810_ok,t100811_ok,t100812_ok,t100813_ok,t100814_ok]
  decide +kernel
def t62906 : CertTree := (.branch false t100805 [(3,t100806),(6,t100807),(8,t100808),(9,t100809)])
theorem t62906_ok : checkTreeNode 12 85 10 [1,4,8,0,6,3,0,7,0,0,2] [] [] t62906 = true := by
  dsimp only [t62906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100805_ok,t100806_ok,t100807_ok,t100808_ok,t100809_ok]
  decide +kernel
def t62905 : CertTree := (.advance 5 7 t100804)
theorem t62905_ok : checkTreeNode 12 85 10 [1,4,0,0,6,3,7,0,8,0,2] [] [] t62905 = true := by
  dsimp only [t62905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100804_ok]
  decide +kernel
def t62904 : CertTree := (.advance 9 11 t100803)
theorem t62904_ok : checkTreeNode 12 85 10 [1,4,0,7,6,3,0,0,0,8,2] [] [] t62904 = true := by
  dsimp only [t62904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100803_ok]
  decide +kernel
def t62903 : CertTree := (.branch false t100798 [(2,t100799),(6,t100800),(7,t100801),(9,t100802)])
theorem t62903_ok : checkTreeNode 12 85 10 [1,4,0,7,6,3,0,0,8,0,2] [] [] t62903 = true := by
  dsimp only [t62903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100798_ok,t100799_ok,t100800_ok,t100801_ok,t100802_ok]
  decide +kernel
def t33562 : CertTree := (.advance 4 6 t62914)
theorem t33562_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,0,0,7,8,2] [] [] t33562 = true := by
  dsimp only [t33562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62914_ok]
  decide +kernel
def t33561 : CertTree := (.advance 4 6 t62913)
theorem t33561_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,0,8,7,0,2] [] [] t33561 = true := by
  dsimp only [t33561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62913_ok]
  decide +kernel
def t33560 : CertTree := (.advance 4 6 t62912)
theorem t33560_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,8,0,7,0,2] [] [] t33560 = true := by
  dsimp only [t33560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62912_ok]
  decide +kernel
def t33559 : CertTree := (.advance 4 6 t62911)
theorem t33559_ok : checkTreeNode 12 85 9 [1,4,0,8,6,3,0,0,7,0,2] [] [] t33559 = true := by
  dsimp only [t33559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62911_ok]
  decide +kernel
def t33558 : CertTree := (.advance 4 6 t62910)
theorem t33558_ok : checkTreeNode 12 85 9 [1,4,8,0,6,3,0,0,7,0,2] [] [] t33558 = true := by
  dsimp only [t33558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62910_ok]
  decide +kernel
def t33557 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t33557_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,0,0,7,0,2] [8] [] t33557 = true := by
  decide +kernel
def t33556 : CertTree := (.advance 4 6 t62909)
theorem t33556_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,0,7,0,8,2] [] [] t33556 = true := by
  dsimp only [t33556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62909_ok]
  decide +kernel
def t33555 : CertTree := (.advance 4 6 t62908)
theorem t33555_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,0,7,8,0,2] [] [] t33555 = true := by
  dsimp only [t33555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62908_ok]
  decide +kernel
def t33554 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33554_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,8,7,0,0,2] [] [] t33554 = true := by
  decide +kernel
def t33553 : CertTree := (.advance 4 6 t62907)
theorem t33553_ok : checkTreeNode 12 85 9 [1,4,0,8,6,3,0,7,0,0,2] [] [] t33553 = true := by
  dsimp only [t33553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62907_ok]
  decide +kernel
def t33552 : CertTree := (.advance 4 6 t62906)
theorem t33552_ok : checkTreeNode 12 85 9 [1,4,8,0,6,3,0,7,0,0,2] [] [] t33552 = true := by
  dsimp only [t33552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62906_ok]
  decide +kernel
def t33551 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t33551_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,0,7,0,0,2] [8] [] t33551 = true := by
  decide +kernel
def t33550 : CertTree := (.conflictDup 5 7 9 11)
theorem t33550_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,7,0,0,8,2] [] [] t33550 = true := by
  decide +kernel
def t33549 : CertTree := (.advance 4 6 t62905)
theorem t33549_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,7,0,8,0,2] [] [] t33549 = true := by
  dsimp only [t33549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62905_ok]
  decide +kernel
def t33548 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33548_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,7,8,0,0,2] [] [] t33548 = true := by
  decide +kernel
def t33547 : CertTree := (.dual 10003 [(278,p 0x175d72d0716830b41442083c718838c2),(972,p 0x5d74c841c420c1c318818c2),(417,p 0x2eba2420e1c318818c2),(555,p 0xba642101c318818c2)] [])
theorem t33547_ok : checkTreeNode 12 85 9 [1,4,0,8,6,3,7,0,0,0,2] [] [] t33547 = true := by
  decide +kernel
def t33546 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(1538,p 0x5d344841c2108),(1923,p 0x174c84202108)] [])
theorem t33546_ok : checkTreeNode 12 85 9 [1,4,8,0,6,3,7,0,0,0,2] [] [] t33546 = true := by
  decide +kernel
def t33545 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t33545_ok : checkTreeNode 12 85 9 [1,4,0,0,6,3,7,0,0,0,2] [8] [] t33545 = true := by
  decide +kernel
def t33544 : CertTree := (.advance 4 6 t62904)
theorem t33544_ok : checkTreeNode 12 85 9 [1,4,0,7,6,3,0,0,0,8,2] [] [] t33544 = true := by
  dsimp only [t33544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62904_ok]
  decide +kernel
def t33543 : CertTree := (.advance 4 6 t62903)
theorem t33543_ok : checkTreeNode 12 85 9 [1,4,0,7,6,3,0,0,8,0,2] [] [] t33543 = true := by
  dsimp only [t33543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62903_ok]
  decide +kernel
def t33542 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t33542_ok : checkTreeNode 12 85 9 [1,4,0,7,6,3,0,8,0,0,2] [] [] t33542 = true := by
  decide +kernel
def t33541 : CertTree := (.dual 10004 [(499,p 0x175d72907128309414420834618830c2),(277,p 0xbaeb908388418420a34618830c2),(692,p 0x1754842018c6),(1385,p 0xba64210)] [])
theorem t33541_ok : checkTreeNode 12 85 9 [1,4,0,7,6,3,8,0,0,0,2] [] [] t33541 = true := by
  decide +kernel
def t33540 : CertTree := (.conflictDup 0 3 3 5)
theorem t33540_ok : checkTreeNode 12 85 9 [1,4,8,7,6,3,0,0,0,0,2] [] [] t33540 = true := by
  decide +kernel
def t33539 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t33539_ok : checkTreeNode 12 85 9 [1,4,0,7,6,3,0,0,0,0,2] [8] [] t33539 = true := by
  decide +kernel
def t16857 : CertTree := (.conflictDup 4 6 9 11)
theorem t16857_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,0,0,7,2] [] [] t16857 = true := by
  decide +kernel
def t16856 : CertTree := (.branch false t33557 [(2,t33558),(3,t33559),(6,t33560),(7,t33561),(9,t33562)])
theorem t16856_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,0,7,0,2] [] [] t16856 = true := by
  dsimp only [t16856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33557_ok,t33558_ok,t33559_ok,t33560_ok,t33561_ok,t33562_ok]
  decide +kernel
def t16855 : CertTree := (.branch false t33551 [(2,t33552),(3,t33553),(6,t33554),(8,t33555),(9,t33556)])
theorem t16855_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,7,0,0,2] [] [] t16855 = true := by
  dsimp only [t16855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33551_ok,t33552_ok,t33553_ok,t33554_ok,t33555_ok,t33556_ok]
  decide +kernel
def t16854 : CertTree := (.branch false t33545 [(2,t33546),(3,t33547),(7,t33548),(8,t33549),(9,t33550)])
theorem t16854_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,7,0,0,0,2] [] [] t16854 = true := by
  dsimp only [t16854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33545_ok,t33546_ok,t33547_ok,t33548_ok,t33549_ok,t33550_ok]
  decide +kernel
def t16853 : CertTree := (.branch false t33539 [(2,t33540),(6,t33541),(7,t33542),(8,t33543),(9,t33544)])
theorem t16853_ok : checkTreeNode 12 85 8 [1,4,0,7,6,3,0,0,0,0,2] [] [] t16853 = true := by
  dsimp only [t16853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33539_ok,t33540_ok,t33541_ok,t33542_ok,t33543_ok,t33544_ok]
  decide +kernel
def t16852 : CertTree := (.dual 10004 [(690,p 0x2ebae992730839478c41862083102),(1034,p 0x174d13c73982108),(1035,p 0x2e9a239ce),(689,p 0x2a9a239ce),(1035,p 0xaa64210)] [])
theorem t16852_ok : checkTreeNode 12 85 8 [1,4,7,0,6,3,0,0,0,0,2] [] [] t16852 = true := by
  decide +kernel
def t16851 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t16851_ok : checkTreeNode 12 85 8 [1,4,0,0,6,3,0,0,0,0,2] [7] [] t16851 = true := by
  decide +kernel
def t7822 : CertTree := (.branch false t16851 [(2,t16852),(3,t16853),(6,t16854),(7,t16855),(8,t16856),(9,t16857)])
theorem t7822_ok : checkTreeNode 12 85 7 [1,4,0,0,6,3,0,0,0,0,2] [] [] t7822 = true := by
  dsimp only [t7822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16851_ok,t16852_ok,t16853_ok,t16854_ok,t16855_ok,t16856_ok,t16857_ok]
  decide +kernel
end Pure12L85
