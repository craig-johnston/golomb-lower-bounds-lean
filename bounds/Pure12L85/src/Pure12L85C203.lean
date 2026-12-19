import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202715 : CertTree := (.conflictDup 4 7 7 9)
theorem t202715_ok : checkTreeNode 12 85 15 [1,5,0,4,9,10,2,14,7,8,3] [] [] t202715 = true := by
  decide +kernel
def t202714 : CertTree := (.conflictDup 2 4 8 11)
theorem t202714_ok : checkTreeNode 12 85 15 [1,5,14,4,9,10,2,0,7,8,3] [] [] t202714 = true := by
  decide +kernel
def t202713 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202713_ok : checkTreeNode 12 85 15 [1,5,0,4,9,10,2,0,7,8,3] [14] [] t202713 = true := by
  decide +kernel
def t202712 : CertTree := (.conflictDup 4 6 8 10)
theorem t202712_ok : checkTreeNode 12 85 15 [1,5,0,4,14,7,2,10,13,8,3] [] [] t202712 = true := by
  decide +kernel
def t202711 : CertTree := (.conflictDup 0 4 8 11)
theorem t202711_ok : checkTreeNode 12 85 15 [1,5,14,4,0,7,2,10,13,8,3] [] [] t202711 = true := by
  decide +kernel
def t202710 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202710_ok : checkTreeNode 12 85 15 [1,5,0,4,0,7,2,10,13,8,3] [14] [] t202710 = true := by
  decide +kernel
def t189321 : CertTree := (.conflictDup 0 4 7 10)
theorem t189321_ok : checkTreeNode 12 85 14 [1,10,12,4,0,5,2,13,8,6,3] [] [] t189321 = true := by
  decide +kernel
def t189320 : CertTree := (.conflictDup 3 5 8 11)
theorem t189320_ok : checkTreeNode 12 85 14 [1,10,12,4,13,5,2,0,8,6,3] [] [] t189320 = true := by
  decide +kernel
def t189319 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189319_ok : checkTreeNode 12 85 14 [1,10,12,4,0,5,2,0,8,6,3] [13] [] t189319 = true := by
  decide +kernel
def t189318 : CertTree := (.conflictDup 6 8 8 10)
theorem t189318_ok : checkTreeNode 12 85 14 [1,5,0,4,12,9,2,13,8,7,3] [] [] t189318 = true := by
  decide +kernel
def t189317 : CertTree := (.conflictDup 1 3 8 11)
theorem t189317_ok : checkTreeNode 12 85 14 [1,5,13,4,12,9,2,0,8,7,3] [] [] t189317 = true := by
  decide +kernel
def t189316 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189316_ok : checkTreeNode 12 85 14 [1,5,0,4,12,9,2,0,8,7,3] [13] [] t189316 = true := by
  decide +kernel
def t189315 : CertTree := (.branch false t202713 [(2,t202714),(7,t202715)])
theorem t189315_ok : checkTreeNode 12 85 14 [1,5,0,4,9,10,2,0,7,8,3] [] [] t189315 = true := by
  dsimp only [t189315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202713_ok,t202714_ok,t202715_ok]
  decide +kernel
def t189314 : CertTree := (.branch false t202710 [(2,t202711),(4,t202712)])
theorem t189314_ok : checkTreeNode 12 85 14 [1,5,0,4,0,7,2,10,13,8,3] [] [] t189314 = true := by
  dsimp only [t189314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202710_ok,t202711_ok,t202712_ok]
  decide +kernel
def t189313 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t189313_ok : checkTreeNode 12 85 14 [1,5,0,4,13,7,2,10,0,8,3] [] [] t189313 = true := by
  decide +kernel
def t189312 : CertTree := (.conflictDup 0 3 5 8)
theorem t189312_ok : checkTreeNode 12 85 14 [1,5,13,4,0,7,2,10,0,8,3] [] [] t189312 = true := by
  decide +kernel
def t189311 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189311_ok : checkTreeNode 12 85 14 [1,5,0,4,0,7,2,10,0,8,3] [13] [] t189311 = true := by
  decide +kernel
def t162846 : CertTree := (.conflictDup 6 8 8 10)
theorem t162846_ok : checkTreeNode 12 85 13 [1,10,0,4,0,5,2,12,8,6,3] [] [] t162846 = true := by
  decide +kernel
def t162845 : CertTree := (.conflictDup 4 6 8 11)
theorem t162845_ok : checkTreeNode 12 85 13 [1,10,0,4,12,5,2,0,8,6,3] [] [] t162845 = true := by
  decide +kernel
def t162844 : CertTree := (.branch false t189319 [(4,t189320),(7,t189321)])
theorem t162844_ok : checkTreeNode 12 85 13 [1,10,12,4,0,5,2,0,8,6,3] [] [] t162844 = true := by
  dsimp only [t162844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189319_ok,t189320_ok,t189321_ok]
  decide +kernel
def t162843 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162843_ok : checkTreeNode 12 85 13 [1,10,0,4,0,5,2,0,8,6,3] [12] [] t162843 = true := by
  decide +kernel
def t162842 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t162842_ok : checkTreeNode 12 85 13 [1,5,0,4,0,9,2,12,8,7,3] [] [] t162842 = true := by
  decide +kernel
def t162841 : CertTree := (.branch false t189316 [(2,t189317),(7,t189318)])
theorem t162841_ok : checkTreeNode 12 85 13 [1,5,0,4,12,9,2,0,8,7,3] [] [] t162841 = true := by
  dsimp only [t162841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189316_ok,t189317_ok,t189318_ok]
  decide +kernel
def t162840 : CertTree := (.conflictDup 0 3 8 11)
theorem t162840_ok : checkTreeNode 12 85 13 [1,5,12,4,0,9,2,0,8,7,3] [] [] t162840 = true := by
  decide +kernel
def t162839 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162839_ok : checkTreeNode 12 85 13 [1,5,0,4,0,9,2,0,8,7,3] [12] [] t162839 = true := by
  decide +kernel
def t162838 : CertTree := (.advance 3 5 t189315)
theorem t162838_ok : checkTreeNode 12 85 13 [1,5,0,4,9,10,2,0,7,8,3] [] [] t162838 = true := by
  dsimp only [t162838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189315_ok]
  decide +kernel
def t162837 : CertTree := (.conflictDup 5 8 8 11)
theorem t162837_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,2,12,10,8,3] [] [] t162837 = true := by
  decide +kernel
def t162836 : CertTree := (.conflictDup 4 7 8 11)
theorem t162836_ok : checkTreeNode 12 85 13 [1,5,0,4,12,7,2,0,10,8,3] [] [] t162836 = true := by
  decide +kernel
def t162835 : CertTree := (.conflictDup 1 4 8 11)
theorem t162835_ok : checkTreeNode 12 85 13 [1,5,12,4,0,7,2,0,10,8,3] [] [] t162835 = true := by
  decide +kernel
def t162834 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162834_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,2,0,10,8,3] [12] [] t162834 = true := by
  decide +kernel
def t162833 : CertTree := (.branch false t189311 [(2,t189312),(4,t189313),(8,t189314)])
theorem t162833_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,2,10,0,8,3] [] [] t162833 = true := by
  dsimp only [t162833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189311_ok,t189312_ok,t189313_ok,t189314_ok]
  decide +kernel
def t124907 : CertTree := (.branch false t162843 [(2,t162844),(4,t162845),(7,t162846)])
theorem t124907_ok : checkTreeNode 12 85 12 [1,10,0,4,0,5,2,0,8,6,3] [] [] t124907 = true := by
  dsimp only [t124907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162843_ok,t162844_ok,t162845_ok,t162846_ok]
  decide +kernel
def t124906 : CertTree := (.branch false t162839 [(2,t162840),(4,t162841),(7,t162842)])
theorem t124906_ok : checkTreeNode 12 85 12 [1,5,0,4,0,9,2,0,8,7,3] [] [] t124906 = true := by
  dsimp only [t124906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162839_ok,t162840_ok,t162841_ok,t162842_ok]
  decide +kernel
def t124905 : CertTree := (.conflictDup 3 5 6 8)
theorem t124905_ok : checkTreeNode 12 85 12 [1,5,0,4,9,0,2,11,8,7,3] [] [] t124905 = true := by
  decide +kernel
def t124904 : CertTree := (.conflictDup 3 5 5 7)
theorem t124904_ok : checkTreeNode 12 85 12 [1,5,0,4,9,11,2,0,8,7,3] [] [] t124904 = true := by
  decide +kernel
def t124903 : CertTree := (.conflictDup 2 4 8 10)
theorem t124903_ok : checkTreeNode 12 85 12 [1,5,11,4,9,0,2,0,8,7,3] [] [] t124903 = true := by
  decide +kernel
def t124902 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124902_ok : checkTreeNode 12 85 12 [1,5,0,4,9,0,2,0,8,7,3] [11] [] t124902 = true := by
  decide +kernel
def t124901 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t124901_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,2,11,9,7,3] [] [] t124901 = true := by
  decide +kernel
def t124900 : CertTree := (.conflictDup 4 6 8 11)
theorem t124900_ok : checkTreeNode 12 85 12 [1,5,0,4,8,11,2,0,9,7,3] [] [] t124900 = true := by
  decide +kernel
def t124899 : CertTree := (.conflictDup 1 3 8 10)
theorem t124899_ok : checkTreeNode 12 85 12 [1,5,11,4,8,0,2,0,9,7,3] [] [] t124899 = true := by
  decide +kernel
def t124898 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124898_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,2,0,9,7,3] [11] [] t124898 = true := by
  decide +kernel
def t124897 : CertTree := (.advance 5 7 t162838)
theorem t124897_ok : checkTreeNode 12 85 12 [1,5,0,4,9,10,2,0,7,8,3] [] [] t124897 = true := by
  dsimp only [t124897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162838_ok]
  decide +kernel
def t124896 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t124896_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,2,11,7,9,3] [] [] t124896 = true := by
  decide +kernel
def t124895 : CertTree := (.conflictDup 4 6 8 11)
theorem t124895_ok : checkTreeNode 12 85 12 [1,5,0,4,11,8,2,0,7,9,3] [] [] t124895 = true := by
  decide +kernel
def t124894 : CertTree := (.conflictDup 1 3 8 10)
theorem t124894_ok : checkTreeNode 12 85 12 [1,5,11,4,0,8,2,0,7,9,3] [] [] t124894 = true := by
  decide +kernel
def t124893 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124893_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,2,0,7,9,3] [11] [] t124893 = true := by
  decide +kernel
def t124892 : CertTree := (.branch false t162834 [(2,t162835),(4,t162836),(7,t162837)])
theorem t124892_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,2,0,10,8,3] [] [] t124892 = true := by
  dsimp only [t124892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162834_ok,t162835_ok,t162836_ok,t162837_ok]
  decide +kernel
def t124891 : CertTree := (.advance 6 8 t162833)
theorem t124891_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,2,10,0,8,3] [] [] t124891 = true := by
  dsimp only [t124891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162833_ok]
  decide +kernel
def t87976 : CertTree := (.conflictDup 5 8 8 11)
theorem t87976_ok : checkTreeNode 12 85 11 [1,0,0,4,0,5,2,10,8,6,3] [] [] t87976 = true := by
  decide +kernel
def t87975 : CertTree := (.conflictDup 4 7 8 11)
theorem t87975_ok : checkTreeNode 12 85 11 [1,0,0,4,10,5,2,0,8,6,3] [] [] t87975 = true := by
  decide +kernel
def t87974 : CertTree := (.conflictDup 2 4 8 10)
theorem t87974_ok : checkTreeNode 12 85 11 [1,0,10,4,0,5,2,0,8,6,3] [] [] t87974 = true := by
  decide +kernel
def t87973 : CertTree := (.advance 0 2 t124907)
theorem t87973_ok : checkTreeNode 12 85 11 [1,10,0,4,0,5,2,0,8,6,3] [] [] t87973 = true := by
  dsimp only [t87973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124907_ok]
  decide +kernel
def t87972 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t87972_ok : checkTreeNode 12 85 11 [1,0,0,4,0,5,2,0,8,6,3] [10] [] t87972 = true := by
  decide +kernel
def t87971 : CertTree := (.advance 5 7 t124906)
theorem t87971_ok : checkTreeNode 12 85 11 [1,5,0,4,0,9,2,0,8,7,3] [] [] t87971 = true := by
  dsimp only [t87971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124906_ok]
  decide +kernel
def t87970 : CertTree := (.branch false t124902 [(2,t124903),(5,t124904),(7,t124905)])
theorem t87970_ok : checkTreeNode 12 85 11 [1,5,0,4,9,0,2,0,8,7,3] [] [] t87970 = true := by
  dsimp only [t87970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124902_ok,t124903_ok,t124904_ok,t124905_ok]
  decide +kernel
def t87969 : CertTree := (.branch false t124898 [(2,t124899),(5,t124900),(7,t124901)])
theorem t87969_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,2,0,9,7,3] [] [] t87969 = true := by
  dsimp only [t87969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124898_ok,t124899_ok,t124900_ok,t124901_ok]
  decide +kernel
def t87968 : CertTree := (.dual 16 [(1,p 0x4c831439882c518828c2),(1,p 0x26418a2c418820c2)] [])
theorem t87968_ok : checkTreeNode 12 85 11 [1,5,0,4,9,0,2,10,7,8,3] [] [] t87968 = true := by
  decide +kernel
def t87967 : CertTree := (.advance 9 11 t124897)
theorem t87967_ok : checkTreeNode 12 85 11 [1,5,0,4,9,10,2,0,7,8,3] [] [] t87967 = true := by
  dsimp only [t87967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124897_ok]
  decide +kernel
def t87966 : CertTree := (.conflictDup 1 3 8 10)
theorem t87966_ok : checkTreeNode 12 85 11 [1,5,10,4,9,0,2,0,7,8,3] [] [] t87966 = true := by
  decide +kernel
def t87965 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87965_ok : checkTreeNode 12 85 11 [1,5,0,4,9,0,2,0,7,8,3] [10] [] t87965 = true := by
  decide +kernel
def t87964 : CertTree := (.branch false t124893 [(2,t124894),(4,t124895),(7,t124896)])
theorem t87964_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,2,0,7,9,3] [] [] t87964 = true := by
  dsimp only [t87964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124893_ok,t124894_ok,t124895_ok,t124896_ok]
  decide +kernel
def t87963 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87963_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,2,7,10,8,3] [] [] t87963 = true := by
  decide +kernel
def t87962 : CertTree := (.dual 10001 [(667,p 0x5cb4a05a4e25262241482c518828c2),(333,p 0x5cb4a05a4e25262239482c418820c2),(1667,p 0x18c6)] [])
theorem t87962_ok : checkTreeNode 12 85 11 [1,5,0,4,0,10,2,7,0,8,3] [] [] t87962 = true := by
  decide +kernel
def t87961 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t87961_ok : checkTreeNode 12 85 11 [1,5,0,4,10,0,2,7,0,8,3] [] [] t87961 = true := by
  decide +kernel
def t87960 : CertTree := (.dual 11 [(1,p 0x5cb4a05a4e4d11ca40a51852882942),(1,p 0x25291e294a)] [])
theorem t87960_ok : checkTreeNode 12 85 11 [1,5,10,4,0,0,2,7,0,8,3] [] [] t87960 = true := by
  decide +kernel
def t87959 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87959_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,2,7,0,8,3] [10] [] t87959 = true := by
  decide +kernel
def t87958 : CertTree := (.advance 9 11 t124892)
theorem t87958_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,2,0,10,8,3] [] [] t87958 = true := by
  dsimp only [t87958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124892_ok]
  decide +kernel
def t87957 : CertTree := (.advance 9 11 t124891)
theorem t87957_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,2,10,0,8,3] [] [] t87957 = true := by
  dsimp only [t87957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124891_ok]
  decide +kernel
def t87956 : CertTree := (.dual 10005 [(222,p 0x5d72d0716830a4144a083c718838c2),(445,p 0x5d72d0714830941442083c718838c2)] [])
theorem t87956_ok : checkTreeNode 12 85 11 [1,5,0,4,10,7,2,0,0,8,3] [] [] t87956 = true := by
  decide +kernel
def t87955 : CertTree := (.dual 5 [(1,p 0xba64a0e21061e3148)] [])
theorem t87955_ok : checkTreeNode 12 85 11 [1,5,10,4,0,7,2,0,0,8,3] [] [] t87955 = true := by
  decide +kernel
def t87954 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87954_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,2,0,0,8,3] [10] [] t87954 = true := by
  decide +kernel
def t87953 : CertTree := (.conflictDup 6 8 9 11)
theorem t87953_ok : checkTreeNode 12 85 11 [1,5,0,4,7,0,2,10,8,9,3] [] [] t87953 = true := by
  decide +kernel
def t87952 : CertTree := (.conflictDup 5 7 9 11)
theorem t87952_ok : checkTreeNode 12 85 11 [1,5,0,4,7,10,2,0,8,9,3] [] [] t87952 = true := by
  decide +kernel
def t87951 : CertTree := (.conflictDup 0 4 8 11)
theorem t87951_ok : checkTreeNode 12 85 11 [1,5,10,4,7,0,2,0,8,9,3] [] [] t87951 = true := by
  decide +kernel
def t87950 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87950_ok : checkTreeNode 12 85 11 [1,5,0,4,7,0,2,0,8,9,3] [10] [] t87950 = true := by
  decide +kernel
def t52018 : CertTree := (.branch false t87972 [(1,t87973),(2,t87974),(4,t87975),(7,t87976)])
theorem t52018_ok : checkTreeNode 12 85 10 [1,0,0,4,0,5,2,0,8,6,3] [] [] t52018 = true := by
  dsimp only [t52018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87972_ok,t87973_ok,t87974_ok,t87975_ok,t87976_ok]
  decide +kernel
def t52017 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t52017_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,2,9,8,7,3] [] [] t52017 = true := by
  decide +kernel
def t52016 : CertTree := (.advance 9 11 t87971)
theorem t52016_ok : checkTreeNode 12 85 10 [1,5,0,4,0,9,2,0,8,7,3] [] [] t52016 = true := by
  dsimp only [t52016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87971_ok]
  decide +kernel
def t52015 : CertTree := (.advance 9 11 t87970)
theorem t52015_ok : checkTreeNode 12 85 10 [1,5,0,4,9,0,2,0,8,7,3] [] [] t52015 = true := by
  dsimp only [t52015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87970_ok]
  decide +kernel
def t52014 : CertTree := (.conflictDup 1 4 8 11)
theorem t52014_ok : checkTreeNode 12 85 10 [1,5,9,4,0,0,2,0,8,7,3] [] [] t52014 = true := by
  decide +kernel
def t52013 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52013_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,2,0,8,7,3] [9] [] t52013 = true := by
  decide +kernel
def t52012 : CertTree := (.advance 9 11 t87969)
theorem t52012_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,2,0,9,7,3] [] [] t52012 = true := by
  dsimp only [t52012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87969_ok]
  decide +kernel
def t52011 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t52011_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,2,9,0,7,3] [] [] t52011 = true := by
  decide +kernel
def t52010 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t52010_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,2,0,0,7,3] [] [] t52010 = true := by
  decide +kernel
def t52009 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t52009_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,2,0,0,7,3] [] [] t52009 = true := by
  decide +kernel
def t52008 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t52008_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,2,0,0,7,3] [9] [] t52008 = true := by
  decide +kernel
def t52007 : CertTree := (.conflictDup 6 8 9 11)
theorem t52007_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,2,9,7,8,3] [] [] t52007 = true := by
  decide +kernel
def t52006 : CertTree := (.conflictDup 5 7 9 11)
theorem t52006_ok : checkTreeNode 12 85 10 [1,5,0,4,0,9,2,0,7,8,3] [] [] t52006 = true := by
  decide +kernel
def t52005 : CertTree := (.branch false t87965 [(2,t87966),(5,t87967),(7,t87968)])
theorem t52005_ok : checkTreeNode 12 85 10 [1,5,0,4,9,0,2,0,7,8,3] [] [] t52005 = true := by
  dsimp only [t52005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87965_ok,t87966_ok,t87967_ok,t87968_ok]
  decide +kernel
def t52004 : CertTree := (.conflictDup 1 4 8 11)
theorem t52004_ok : checkTreeNode 12 85 10 [1,5,9,4,0,0,2,0,7,8,3] [] [] t52004 = true := by
  decide +kernel
def t52003 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52003_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,2,0,7,8,3] [9] [] t52003 = true := by
  decide +kernel
def t52002 : CertTree := (.advance 5 7 t87964)
theorem t52002_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,2,0,7,9,3] [] [] t52002 = true := by
  dsimp only [t52002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87964_ok]
  decide +kernel
def t52001 : CertTree := (.dual 10001 [(641,p 0x5cb5245a902d4722394834518828c2),(513,p 0x5cb5245a902d471e29482c418820c2),(384,p 0xb528294a)] [])
theorem t52001_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,2,9,7,0,3] [] [] t52001 = true := by
  decide +kernel
def t52000 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t52000_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,2,0,7,0,3] [] [] t52000 = true := by
  decide +kernel
def t51999 : CertTree := (.dual 9998 [(227,p 0xb96a4972d0716831320a40e51872883942),(1137,p 0x172d49264a0e21061e2948),(454,p 0xb96a49121071a2948)] [])
theorem t51999_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,2,0,7,0,3] [] [] t51999 = true := by
  decide +kernel
def t51998 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t51998_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,2,0,7,0,3] [9] [] t51998 = true := by
  decide +kernel
def t51997 : CertTree := (.conflictDup 3 5 9 11)
theorem t51997_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,2,0,7,9,3] [] [] t51997 = true := by
  decide +kernel
def t51996 : CertTree := (.dual 10001 [(641,p 0xb96a48b5205a8e4c8314398834518828c2),(513,p 0x5cb5245a902d4726398a2c418820c2),(384,p 0xb528318c)] [])
theorem t51996_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,2,9,7,0,3] [] [] t51996 = true := by
  decide +kernel
def t51995 : CertTree := (.dual 4999 [(238,p 0xb96a4972d071683094144a083c718838c2),(238,p 0x2e5a924c941c420c24418820c2),(1667,p 0x5294)] [])
theorem t51995_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,2,0,7,0,3] [] [] t51995 = true := by
  decide +kernel
def t51994 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t51994_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,2,0,7,0,3] [] [] t51994 = true := by
  decide +kernel
def t51993 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51993_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,2,0,7,0,3] [9] [] t51993 = true := by
  decide +kernel
def t51992 : CertTree := (.branch false t87959 [(2,t87960),(4,t87961),(5,t87962),(8,t87963)])
theorem t51992_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,2,7,0,8,3] [] [] t51992 = true := by
  dsimp only [t51992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87959_ok,t87960_ok,t87961_ok,t87962_ok,t87963_ok]
  decide +kernel
def t51991 : CertTree := (.branch false t87954 [(2,t87955),(4,t87956),(7,t87957),(8,t87958)])
theorem t51991_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,2,0,0,8,3] [] [] t51991 = true := by
  dsimp only [t51991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87954_ok,t87955_ok,t87956_ok,t87957_ok,t87958_ok]
  decide +kernel
def t51990 : CertTree := (.branch false t87950 [(2,t87951),(5,t87952),(7,t87953)])
theorem t51990_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,2,0,8,9,3] [] [] t51990 = true := by
  dsimp only [t51990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87950_ok,t87951_ok,t87952_ok,t87953_ok]
  decide +kernel
def t51989 : CertTree := (.conflictDup 3 5 6 8)
theorem t51989_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,2,9,8,0,3] [] [] t51989 = true := by
  decide +kernel
def t51988 : CertTree := (.conflictDup 3 5 5 7)
theorem t51988_ok : checkTreeNode 12 85 10 [1,5,0,4,7,9,2,0,8,0,3] [] [] t51988 = true := by
  decide +kernel
def t51987 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t51987_ok : checkTreeNode 12 85 10 [1,5,9,4,7,0,2,0,8,0,3] [] [] t51987 = true := by
  decide +kernel
def t51986 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51986_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,2,0,8,0,3] [9] [] t51986 = true := by
  decide +kernel
def t27394 : CertTree := (.advance 9 11 t52018)
theorem t27394_ok : checkTreeNode 12 85 9 [1,0,0,4,0,5,2,0,8,6,3] [] [] t27394 = true := by
  dsimp only [t27394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52018_ok]
  decide +kernel
def t27393 : CertTree := (.dual 9996 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t27393_ok : checkTreeNode 12 85 9 [1,0,0,4,0,5,2,8,0,6,3] [] [] t27393 = true := by
  decide +kernel
def t27392 : CertTree := (.dual 13 [(1,p 0x5d72d071283084146962882),(1,p 0x1744841c38e1882)] [])
theorem t27392_ok : checkTreeNode 12 85 9 [1,0,0,4,8,5,2,0,0,6,3] [] [] t27392 = true := by
  decide +kernel
def t27391 : CertTree := (.dual 40 [(2,p 0xbae5a0e2d062241481ca3162882),(2,p 0xba64a0e21061e394814a3122082),(1,p 0x4d121070a1082),(5,p 0x25290a1082)] [])
theorem t27391_ok : checkTreeNode 12 85 9 [1,0,8,4,0,5,2,0,0,6,3] [] [] t27391 = true := by
  decide +kernel
def t27390 : CertTree := (.conflictDup 0 2 9 11)
theorem t27390_ok : checkTreeNode 12 85 9 [1,8,0,4,0,5,2,0,0,6,3] [] [] t27390 = true := by
  decide +kernel
def t27389 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t27389_ok : checkTreeNode 12 85 9 [1,0,0,4,0,5,2,0,0,6,3] [8] [] t27389 = true := by
  decide +kernel
def t27388 : CertTree := (.branch false t52013 [(2,t52014),(4,t52015),(5,t52016),(7,t52017)])
theorem t27388_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,0,8,7,3] [] [] t27388 = true := by
  dsimp only [t27388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52013_ok,t52014_ok,t52015_ok,t52016_ok,t52017_ok]
  decide +kernel
def t27387 : CertTree := (.conflictDup 6 8 9 11)
theorem t27387_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,8,0,7,3] [] [] t27387 = true := by
  decide +kernel
def t27386 : CertTree := (.conflictDup 5 7 9 11)
theorem t27386_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,2,0,0,7,3] [] [] t27386 = true := by
  decide +kernel
def t27385 : CertTree := (.branch false t52008 [(2,t52009),(5,t52010),(7,t52011),(8,t52012)])
theorem t27385_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,2,0,0,7,3] [] [] t27385 = true := by
  dsimp only [t27385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52008_ok,t52009_ok,t52010_ok,t52011_ok,t52012_ok]
  decide +kernel
def t27384 : CertTree := (.dual 10000 [(3333,p 0x1744841c79a2948),(3334,p 0x4210)] [])
theorem t27384_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,2,0,0,7,3] [] [] t27384 = true := by
  decide +kernel
def t27383 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t27383_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,0,0,7,3] [8] [] t27383 = true := by
  decide +kernel
def t27382 : CertTree := (.branch false t52003 [(2,t52004),(4,t52005),(5,t52006),(7,t52007)])
theorem t27382_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,0,7,8,3] [] [] t27382 = true := by
  dsimp only [t27382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52003_ok,t52004_ok,t52005_ok,t52006_ok,t52007_ok]
  decide +kernel
def t27381 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27381_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,8,7,0,3] [] [] t27381 = true := by
  decide +kernel
def t27380 : CertTree := (.branch false t51998 [(2,t51999),(4,t52000),(7,t52001),(9,t52002)])
theorem t27380_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,2,0,7,0,3] [] [] t27380 = true := by
  dsimp only [t27380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51998_ok,t51999_ok,t52000_ok,t52001_ok,t52002_ok]
  decide +kernel
def t27379 : CertTree := (.branch false t51993 [(2,t51994),(5,t51995),(7,t51996),(9,t51997)])
theorem t27379_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,2,0,7,0,3] [] [] t27379 = true := by
  dsimp only [t27379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51993_ok,t51994_ok,t51995_ok,t51996_ok,t51997_ok]
  decide +kernel
def t27378 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27378_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,2,0,7,0,3] [] [] t27378 = true := by
  decide +kernel
def t27377 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27377_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,0,7,0,3] [8] [] t27377 = true := by
  decide +kernel
def t27376 : CertTree := (.advance 6 8 t51992)
theorem t27376_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,7,0,8,3] [] [] t27376 = true := by
  dsimp only [t27376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51992_ok]
  decide +kernel
def t27375 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27375_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,7,8,0,3] [] [] t27375 = true := by
  decide +kernel
def t27374 : CertTree := (.dual 10002 [(294,p 0x175cb4a05a4e25262241482c518828c2),(294,p 0x175cb4a0524e25262239482c418820c2),(883,p 0xbae4a5025271e314824418820c2),(2058,p 0x5294)] [])
theorem t27374_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,2,7,0,0,3] [] [] t27374 = true := by
  decide +kernel
def t27373 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27373_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,2,7,0,0,3] [] [] t27373 = true := by
  decide +kernel
def t27372 : CertTree := (.dual 10000 [(357,p 0x175cb4a05a4e4d11ca40c51852882942),(357,p 0x175cb4a05a4e4d11ca40a51852882942),(715,p 0x2ea92940949c8962948),(1071,p 0x2d4a1a294a)] [])
theorem t27372_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,2,7,0,0,3] [] [] t27372 = true := by
  decide +kernel
def t27371 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t27371_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,2,7,0,0,3] [8] [] t27371 = true := by
  decide +kernel
def t27370 : CertTree := (.advance 5 7 t51991)
theorem t27370_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,2,0,0,8,3] [] [] t27370 = true := by
  dsimp only [t27370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51991_ok]
  decide +kernel
def t27369 : CertTree := (.dual 10003 [(556,p 0x172d492e4a0e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t27369_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,2,0,8,0,3] [] [] t27369 = true := by
  decide +kernel
def t27368 : CertTree := (.dual 10002 [(294,p 0x175cb4a05a4e25262241482c518828c2),(294,p 0x175cb4a0524e25262239482c418820c2),(883,p 0xbae4a5025271e314824418820c2),(2058,p 0x5294)] [])
theorem t27368_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,2,8,0,0,3] [] [] t27368 = true := by
  decide +kernel
def t27367 : CertTree := (.dual 10006 [(541,p 0x175d72d071683094144a083c718838c2),(270,p 0x5d74c941c420c2c418820c2),(1081,p 0x2a4a52)] [])
theorem t27367_ok : checkTreeNode 12 85 9 [1,5,0,4,8,7,2,0,0,0,3] [] [] t27367 = true := by
  decide +kernel
def t27366 : CertTree := (.dual 9998 [(275,p 0x175d72d0716831120a40e51872883942),(688,p 0x2eba64a0e21061a2948),(230,p 0x2eba2420e21061a2948),(779,p 0x175d121071a2948),(230,p 0x5d344841c294a)] [])
theorem t27366_ok : checkTreeNode 12 85 9 [1,5,8,4,0,7,2,0,0,0,3] [] [] t27366 = true := by
  decide +kernel
def t27365 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t27365_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,2,0,0,0,3] [8] [] t27365 = true := by
  decide +kernel
def t27364 : CertTree := (.conflictDup 3 5 9 11)
theorem t27364_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,2,0,0,8,3] [] [] t27364 = true := by
  decide +kernel
def t27363 : CertTree := (.branch false t51986 [(2,t51987),(5,t51988),(7,t51989),(9,t51990)])
theorem t27363_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,2,0,8,0,3] [] [] t27363 = true := by
  dsimp only [t27363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51986_ok,t51987_ok,t51988_ok,t51989_ok,t51990_ok]
  decide +kernel
def t27362 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27362_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,2,8,0,0,3] [] [] t27362 = true := by
  decide +kernel
def t27361 : CertTree := (.dual 10006 [(541,p 0x175d72d071683094144a083c718838c2),(270,p 0x5d74c941c420c2c418820c2),(1081,p 0x2a4a52)] [])
theorem t27361_ok : checkTreeNode 12 85 9 [1,5,0,4,7,8,2,0,0,0,3] [] [] t27361 = true := by
  decide +kernel
def t27360 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t27360_ok : checkTreeNode 12 85 9 [1,5,8,4,7,0,2,0,0,0,3] [] [] t27360 = true := by
  decide +kernel
def t27359 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t27359_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,2,0,0,0,3] [8] [] t27359 = true := by
  decide +kernel
def t13718 : CertTree := (.branch false t27389 [(1,t27390),(2,t27391),(4,t27392),(7,t27393),(8,t27394)])
theorem t13718_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,2,0,0,6,3] [] [] t13718 = true := by
  dsimp only [t13718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27389_ok,t27390_ok,t27391_ok,t27392_ok,t27393_ok,t27394_ok]
  decide +kernel
def t13717 : CertTree := (.branch false t27383 [(2,t27384),(4,t27385),(5,t27386),(7,t27387),(8,t27388)])
theorem t13717_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,2,0,0,7,3] [] [] t13717 = true := by
  dsimp only [t13717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27383_ok,t27384_ok,t27385_ok,t27386_ok,t27387_ok,t27388_ok]
  decide +kernel
def t13716 : CertTree := (.branch false t27377 [(2,t27378),(4,t27379),(5,t27380),(7,t27381),(9,t27382)])
theorem t13716_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,2,0,7,0,3] [] [] t13716 = true := by
  dsimp only [t13716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27377_ok,t27378_ok,t27379_ok,t27380_ok,t27381_ok,t27382_ok]
  decide +kernel
def t13715 : CertTree := (.branch false t27371 [(2,t27372),(4,t27373),(5,t27374),(8,t27375),(9,t27376)])
theorem t13715_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,2,7,0,0,3] [] [] t13715 = true := by
  dsimp only [t13715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27371_ok,t27372_ok,t27373_ok,t27374_ok,t27375_ok,t27376_ok]
  decide +kernel
def t13714 : CertTree := (.branch false t27365 [(2,t27366),(4,t27367),(7,t27368),(8,t27369),(9,t27370)])
theorem t13714_ok : checkTreeNode 12 85 8 [1,5,0,4,0,7,2,0,0,0,3] [] [] t13714 = true := by
  dsimp only [t13714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27365_ok,t27366_ok,t27367_ok,t27368_ok,t27369_ok,t27370_ok]
  decide +kernel
def t13713 : CertTree := (.branch false t27359 [(2,t27360),(5,t27361),(7,t27362),(8,t27363),(9,t27364)])
theorem t13713_ok : checkTreeNode 12 85 8 [1,5,0,4,7,0,2,0,0,0,3] [] [] t13713 = true := by
  dsimp only [t13713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27359_ok,t27360_ok,t27361_ok,t27362_ok,t27363_ok,t27364_ok]
  decide +kernel
def t13712 : CertTree := (.dual 10000 [(294,p 0x2ebae5a0e4d11ca40c51852882942),(294,p 0x2ebae5a0e4d11ca40a51852882942),(294,p 0x5d74c841c89a2948),(883,p 0x5d744841c79a2948),(294,p 0x174d121071e294a)] [])
theorem t13712_ok : checkTreeNode 12 85 8 [1,5,7,4,0,0,2,0,0,0,3] [] [] t13712 = true := by
  decide +kernel
def t13711 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t13711_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,2,0,0,0,3] [7] [] t13711 = true := by
  decide +kernel
def t6195 : CertTree := (.advance 5 7 t13718)
theorem t6195_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,2,0,0,6,3] [] [] t6195 = true := by
  dsimp only [t6195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13718_ok]
  decide +kernel
def t6194 : CertTree := (.dual 10003 [(1429,p 0x2e5a9254941c4a0c3c72905922082),(714,p 0x2d4a0a1082)] [])
theorem t6194_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,2,0,6,0,3] [] [] t6194 = true := by
  decide +kernel
def t6193 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t6193_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,2,6,0,0,3] [] [] t6193 = true := by
  decide +kernel
def t6192 : CertTree := (.dual 48 [(2,p 0x175d72d071283084146962882),(1,p 0xbaeb9283884185922082),(2,p 0xbaeb9083884184922082),(3,p 0x5d744841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t6192_ok : checkTreeNode 12 85 7 [1,0,0,4,6,5,2,0,0,0,3] [] [] t6192 = true := by
  decide +kernel
def t6191 : CertTree := (.dual 10005 [(337,p 0x2ebae5a0e2d062241481ca31e3882),(240,p 0x2ebae5a0e29061e39481ca3122082),(529,p 0x175d3250710830f14a4122082),(673,p 0x1725290a1082)] [])
theorem t6191_ok : checkTreeNode 12 85 7 [1,0,6,4,0,5,2,0,0,0,3] [] [] t6191 = true := by
  decide +kernel
def t6190 : CertTree := (.conflictDup 0 2 5 7)
theorem t6190_ok : checkTreeNode 12 85 7 [1,6,0,4,0,5,2,0,0,0,3] [] [] t6190 = true := by
  decide +kernel
def t6189 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t6189_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,2,0,0,0,3] [6] [] t6189 = true := by
  decide +kernel
def t6188 : CertTree := (.branch false t13711 [(2,t13712),(4,t13713),(5,t13714),(7,t13715),(8,t13716),(9,t13717)])
theorem t6188_ok : checkTreeNode 12 85 7 [1,5,0,4,0,0,2,0,0,0,3] [] [] t6188 = true := by
  dsimp only [t6188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13711_ok,t13712_ok,t13713_ok,t13714_ok,t13715_ok,t13716_ok,t13717_ok]
  decide +kernel
def t2298 : CertTree := (.dual 10002 [(800,p 0x5d72d281693934482905962882),(133,p 0x5d72d281693933c72905922082),(134,p 0x5d725281293912c52904922082),(533,p 0x16a50631848a1082),(467,p 0x2d4a0a1082)] [])
theorem t2298_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,5,0,0,3] [] [] t2298 = true := by
  decide +kernel
def t2297 : CertTree := (.branch false t6189 [(1,t6190),(2,t6191),(4,t6192),(7,t6193),(8,t6194),(9,t6195)])
theorem t2297_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,2,0,0,0,3] [] [] t2297 = true := by
  dsimp only [t2297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6189_ok,t6190_ok,t6191_ok,t6192_ok,t6193_ok,t6194_ok,t6195_ok]
  decide +kernel
def t2296 : CertTree := (.dual 10002 [(370,p 0x5d75cb41c99062883107962882),(124,p 0x5d75cb41c89062883107962882),(370,p 0x5d75cb41c89062873106962882),(124,p 0x5d74c941c78e62873105922082),(61,p 0x2e52521cc60a1082),(1111,p 0x1725290a1082)] [])
theorem t2296_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,2,0,0,0,3] [] [] t2296 = true := by
  decide +kernel
def t2295 : CertTree := (.dual 10002 [(857,p 0x5d75cb41c99e39481ca3162882),(143,p 0x2eba2420e44b14a4122082),(143,p 0xbae890839114a5122082),(143,p 0xbae890838f14a5122082),(143,p 0x2e9a2420e1cc60e1882)] [])
theorem t2295_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,2,0,0,0,3] [] [] t2295 = true := by
  decide +kernel
def t2294 : CertTree := (.advance 0 2 t6188)
theorem t2294_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,2,0,0,0,3] [] [] t2294 = true := by
  dsimp only [t2294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6188_ok]
  decide +kernel
end Pure12L85
