import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t166963 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t166963_ok : checkTreeNode 12 85 13 [1,0,9,0,4,10,7,12,6,2,3] [] [] t166963 = true := by
  decide +kernel
def t166962 : CertTree := (.conflictDup 2 4 4 7)
theorem t166962_ok : checkTreeNode 12 85 13 [1,0,9,12,4,10,7,0,6,2,3] [] [] t166962 = true := by
  decide +kernel
def t166961 : CertTree := (.conflictDup 1 3 4 7)
theorem t166961_ok : checkTreeNode 12 85 13 [1,12,9,0,4,10,7,0,6,2,3] [] [] t166961 = true := by
  decide +kernel
def t166960 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t166960_ok : checkTreeNode 12 85 13 [1,0,9,0,4,10,7,0,6,2,3] [12] [] t166960 = true := by
  decide +kernel
def t166959 : CertTree := (.conflictDup 2 5 7 11)
theorem t166959_ok : checkTreeNode 12 85 13 [1,0,9,10,4,0,7,12,6,2,3] [] [] t166959 = true := by
  decide +kernel
def t166958 : CertTree := (.conflictDup 2 4 5 7)
theorem t166958_ok : checkTreeNode 12 85 13 [1,0,9,10,4,12,7,0,6,2,3] [] [] t166958 = true := by
  decide +kernel
def t166957 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t166957_ok : checkTreeNode 12 85 13 [1,12,9,10,4,0,7,0,6,2,3] [] [] t166957 = true := by
  decide +kernel
def t166956 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t166956_ok : checkTreeNode 12 85 13 [1,0,9,10,4,0,7,0,6,2,3] [12] [] t166956 = true := by
  decide +kernel
def t131050 : CertTree := (.branch false t166960 [(1,t166961),(3,t166962),(7,t166963)])
theorem t131050_ok : checkTreeNode 12 85 12 [1,0,9,0,4,10,7,0,6,2,3] [] [] t131050 = true := by
  dsimp only [t131050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166960_ok,t166961_ok,t166962_ok,t166963_ok]
  decide +kernel
def t131049 : CertTree := (.branch false t166956 [(1,t166957),(5,t166958),(7,t166959)])
theorem t131049_ok : checkTreeNode 12 85 12 [1,0,9,10,4,0,7,0,6,2,3] [] [] t131049 = true := by
  dsimp only [t131049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166956_ok,t166957_ok,t166958_ok,t166959_ok]
  decide +kernel
def t93106 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t93106_ok : checkTreeNode 12 85 11 [1,0,9,0,4,0,7,10,6,2,3] [] [] t93106 = true := by
  decide +kernel
def t93105 : CertTree := (.advance 8 11 t131050)
theorem t93105_ok : checkTreeNode 12 85 11 [1,0,9,0,4,10,7,0,6,2,3] [] [] t93105 = true := by
  dsimp only [t93105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131050_ok]
  decide +kernel
def t93104 : CertTree := (.advance 8 11 t131049)
theorem t93104_ok : checkTreeNode 12 85 11 [1,0,9,10,4,0,7,0,6,2,3] [] [] t93104 = true := by
  dsimp only [t93104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131049_ok]
  decide +kernel
def t93103 : CertTree := (.conflictDup 0 2 8 11)
theorem t93103_ok : checkTreeNode 12 85 11 [1,10,9,0,4,0,7,0,6,2,3] [] [] t93103 = true := by
  decide +kernel
def t93102 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t93102_ok : checkTreeNode 12 85 11 [1,0,9,0,4,0,7,0,6,2,3] [10] [] t93102 = true := by
  decide +kernel
def t93101 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t93101_ok : checkTreeNode 12 85 11 [1,0,7,0,4,0,9,10,6,2,3] [] [] t93101 = true := by
  decide +kernel
def t93100 : CertTree := (.dual 10001 [(1667,p 0xb90838d14830e1882),(1666,p 0x421010840a1082)] [])
theorem t93100_ok : checkTreeNode 12 85 11 [1,0,7,0,4,10,9,0,6,2,3] [] [] t93100 = true := by
  decide +kernel
def t93099 : CertTree := (.dual 10001 [(1667,p 0x1721071e398a18c40e1882),(1666,p 0x421018c60a1082)] [])
theorem t93099_ok : checkTreeNode 12 85 11 [1,0,7,10,4,0,9,0,6,2,3] [] [] t93099 = true := by
  decide +kernel
def t93098 : CertTree := (.conflictDup 0 2 8 11)
theorem t93098_ok : checkTreeNode 12 85 11 [1,10,7,0,4,0,9,0,6,2,3] [] [] t93098 = true := by
  decide +kernel
def t93097 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t93097_ok : checkTreeNode 12 85 11 [1,0,7,0,4,0,9,0,6,2,3] [10] [] t93097 = true := by
  decide +kernel
def t56500 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t56500_ok : checkTreeNode 12 85 10 [1,0,0,0,4,0,7,9,6,2,3] [] [] t56500 = true := by
  decide +kernel
def t56499 : CertTree := (.dual 10000 [(714,p 0x2e5a0e21061a58e1882),(2857,p 0x21081638a1082),(715,p 0x21081238a1082)] [])
theorem t56499_ok : checkTreeNode 12 85 10 [1,0,0,0,4,9,7,0,6,2,3] [] [] t56499 = true := by
  decide +kernel
def t56498 : CertTree := (.dual 8 [(1,p 0x5c941c78e628631058e1882),(1,p 0x421034631438a1082),(1,p 0x10840631838a1082)] [])
theorem t56498_ok : checkTreeNode 12 85 10 [1,0,0,9,4,0,7,0,6,2,3] [] [] t56498 = true := by
  decide +kernel
def t56497 : CertTree := (.branch false t93102 [(1,t93103),(3,t93104),(5,t93105),(7,t93106)])
theorem t56497_ok : checkTreeNode 12 85 10 [1,0,9,0,4,0,7,0,6,2,3] [] [] t56497 = true := by
  dsimp only [t56497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93102_ok,t93103_ok,t93104_ok,t93105_ok,t93106_ok]
  decide +kernel
def t56496 : CertTree := (.dual 10000 [(909,p 0x5ca41c78e628b2c318818c2),(909,p 0x10840d18c51618c6),(1818,p 0x421018c61618c6),(909,p 0x421018c61218c6),(1819,p 0x631818c6)] [])
theorem t56496_ok : checkTreeNode 12 85 10 [1,9,0,0,4,0,7,0,6,2,3] [] [] t56496 = true := by
  decide +kernel
def t56495 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t56495_ok : checkTreeNode 12 85 10 [1,0,0,0,4,0,7,0,6,2,3] [9] [] t56495 = true := by
  decide +kernel
def t56494 : CertTree := (.dual 10 [(1,p 0x2678e628d14830e1882),(1,p 0x2278c628b10830e1882),(1,p 0x79a318a14840a1082)] [])
theorem t56494_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,0,9,6,2,3] [] [] t56494 = true := by
  decide +kernel
def t56493 : CertTree := (.branch false t93097 [(1,t93098),(3,t93099),(5,t93100),(7,t93101)])
theorem t56493_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,9,0,6,2,3] [] [] t56493 = true := by
  dsimp only [t56493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93097_ok,t93098_ok,t93099_ok,t93100_ok,t93101_ok]
  decide +kernel
def t56492 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(1666,p 0x2239ce10840a1082)] [])
theorem t56492_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,0,0,6,2,3] [] [] t56492 = true := by
  decide +kernel
def t56491 : CertTree := (.dual 10001 [(1667,p 0x2e89e398a18c40e1882),(1666,p 0x44f18c60a1082)] [])
theorem t56491_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,0,0,6,2,3] [] [] t56491 = true := by
  decide +kernel
def t56490 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t56490_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,0,0,6,2,3] [] [] t56490 = true := by
  decide +kernel
def t56489 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t56489_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,0,0,6,2,3] [9] [] t56489 = true := by
  decide +kernel
def t30225 : CertTree := (.branch false t56495 [(1,t56496),(2,t56497),(3,t56498),(5,t56499),(7,t56500)])
theorem t30225_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,7,0,6,2,3] [] [] t30225 = true := by
  dsimp only [t30225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56495_ok,t56496_ok,t56497_ok,t56498_ok,t56499_ok,t56500_ok]
  decide +kernel
def t30224 : CertTree := (.branch false t56489 [(1,t56490),(3,t56491),(5,t56492),(6,t56493),(7,t56494)])
theorem t30224_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,0,0,6,2,3] [] [] t30224 = true := by
  dsimp only [t30224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56489_ok,t56490_ok,t56491_ok,t56492_ok,t56493_ok,t56494_ok]
  decide +kernel
def t15291 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t15291_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,7,6,2,3] [] [] t15291 = true := by
  decide +kernel
def t15290 : CertTree := (.advance 8 10 t30225)
theorem t15290_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,7,0,6,2,3] [] [] t15290 = true := by
  dsimp only [t15290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30225_ok]
  decide +kernel
def t15289 : CertTree := (.conflictDup 4 6 8 11)
theorem t15289_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,0,0,6,2,3] [] [] t15289 = true := by
  decide +kernel
def t15288 : CertTree := (.conflictDup 3 5 8 11)
theorem t15288_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,0,0,6,2,3] [] [] t15288 = true := by
  decide +kernel
def t15287 : CertTree := (.advance 8 10 t30224)
theorem t15287_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,0,0,6,2,3] [] [] t15287 = true := by
  dsimp only [t15287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30224_ok]
  decide +kernel
def t15286 : CertTree := (.conflictDup 0 2 8 10)
theorem t15286_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,0,0,6,2,3] [] [] t15286 = true := by
  decide +kernel
def t15285 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t15285_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,0,6,2,3] [7] [] t15285 = true := by
  decide +kernel
def t7169 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t7169_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,0,0,2,3] [6] [] t7169 = true := by
  decide +kernel
def t7168 : CertTree := (.branch false t15285 [(1,t15286),(2,t15287),(3,t15288),(5,t15289),(6,t15290),(7,t15291)])
theorem t7168_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,0,6,2,3] [] [] t7168 = true := by
  dsimp only [t7168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15285_ok,t15286_ok,t15287_ok,t15288_ok,t15289_ok,t15290_ok,t15291_ok]
  decide +kernel
end Pure12L85
