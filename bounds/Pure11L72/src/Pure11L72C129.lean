import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210268 : CertTree := (.conflictDup 1 4 7 10)
theorem t210268_ok : checkTreeNode 11 72 14 [1,11,6,4,0,7,2,13,3,5] [] [] t210268 = true := by
  decide +kernel
def t210267 : CertTree := (.conflictDup 0 4 4 7)
theorem t210267_ok : checkTreeNode 11 72 14 [1,11,6,4,13,7,2,0,3,5] [] [] t210267 = true := by
  decide +kernel
def t210266 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210266_ok : checkTreeNode 11 72 14 [1,11,6,4,0,7,2,0,3,5] [13] [] t210266 = true := by
  decide +kernel
def t210265 : CertTree := (.conflictDup 1 4 7 10)
theorem t210265_ok : checkTreeNode 11 72 14 [1,10,8,4,0,5,2,13,3,6] [] [] t210265 = true := by
  decide +kernel
def t210264 : CertTree := (.conflictDup 1 3 4 6)
theorem t210264_ok : checkTreeNode 11 72 14 [1,10,8,4,13,5,2,0,3,6] [] [] t210264 = true := by
  decide +kernel
def t210263 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210263_ok : checkTreeNode 11 72 14 [1,10,8,4,0,5,2,0,3,6] [13] [] t210263 = true := by
  decide +kernel
def t210262 : CertTree := (.conflictDup 3 7 7 10)
theorem t210262_ok : checkTreeNode 11 72 14 [1,5,0,4,8,9,2,13,3,7] [] [] t210262 = true := by
  decide +kernel
def t210261 : CertTree := (.conflictDup 0 3 4 7)
theorem t210261_ok : checkTreeNode 11 72 14 [1,5,13,4,8,9,2,0,3,7] [] [] t210261 = true := by
  decide +kernel
def t210260 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210260_ok : checkTreeNode 11 72 14 [1,5,0,4,8,9,2,0,3,7] [13] [] t210260 = true := by
  decide +kernel
def t188406 : CertTree := (.branch false t210266 [(4,t210267),(7,t210268)])
theorem t188406_ok : checkTreeNode 11 72 13 [1,11,6,4,0,7,2,0,3,5] [] [] t188406 = true := by
  dsimp only [t188406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210266_ok,t210267_ok,t210268_ok]
  decide +kernel
def t188405 : CertTree := (.conflictDup 3 5 6 8)
theorem t188405_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,2,12,3,5] [] [] t188405 = true := by
  decide +kernel
def t188404 : CertTree := (.conflictDup 0 3 4 6)
theorem t188404_ok : checkTreeNode 11 72 13 [1,6,12,4,10,9,2,0,3,5] [] [] t188404 = true := by
  decide +kernel
def t188403 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t188403_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,2,0,3,5] [12] [] t188403 = true := by
  decide +kernel
def t188402 : CertTree := (.conflictDup 1 4 7 10)
theorem t188402_ok : checkTreeNode 11 72 13 [1,6,10,4,0,9,2,12,3,5] [] [] t188402 = true := by
  decide +kernel
def t188401 : CertTree := (.conflictDup 0 4 4 6)
theorem t188401_ok : checkTreeNode 11 72 13 [1,6,10,4,12,9,2,0,3,5] [] [] t188401 = true := by
  decide +kernel
def t188400 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188400_ok : checkTreeNode 11 72 13 [1,6,10,4,0,9,2,0,3,5] [12] [] t188400 = true := by
  decide +kernel
def t188399 : CertTree := (.branch false t210263 [(4,t210264),(7,t210265)])
theorem t188399_ok : checkTreeNode 11 72 13 [1,10,8,4,0,5,2,0,3,6] [] [] t188399 = true := by
  dsimp only [t188399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210263_ok,t210264_ok,t210265_ok]
  decide +kernel
def t188398 : CertTree := (.branch false t210260 [(2,t210261),(7,t210262)])
theorem t188398_ok : checkTreeNode 11 72 13 [1,5,0,4,8,9,2,0,3,7] [] [] t188398 = true := by
  dsimp only [t188398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210260_ok,t210261_ok,t210262_ok]
  decide +kernel
def t188397 : CertTree := (.conflictDup 3 7 7 10)
theorem t188397_ok : checkTreeNode 11 72 13 [1,5,0,4,10,7,2,12,3,8] [] [] t188397 = true := by
  decide +kernel
def t188396 : CertTree := (.conflictDup 1 3 4 6)
theorem t188396_ok : checkTreeNode 11 72 13 [1,5,12,4,10,7,2,0,3,8] [] [] t188396 = true := by
  decide +kernel
def t188395 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188395_ok : checkTreeNode 11 72 13 [1,5,0,4,10,7,2,0,3,8] [12] [] t188395 = true := by
  decide +kernel
def t188394 : CertTree := (.conflictDup 1 3 7 9)
theorem t188394_ok : checkTreeNode 11 72 13 [1,5,10,4,0,7,2,12,3,8] [] [] t188394 = true := by
  decide +kernel
def t188393 : CertTree := (.conflictDup 1 4 4 6)
theorem t188393_ok : checkTreeNode 11 72 13 [1,5,10,4,12,7,2,0,3,8] [] [] t188393 = true := by
  decide +kernel
def t188392 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t188392_ok : checkTreeNode 11 72 13 [1,5,10,4,0,7,2,0,3,8] [12] [] t188392 = true := by
  decide +kernel
def t157931 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t157931_ok : checkTreeNode 11 72 12 [1,0,6,4,0,7,2,11,3,5] [] [] t157931 = true := by
  decide +kernel
def t157930 : CertTree := (.dual 9999 [(667,p 0x2a520e2506162082),(666,p 0x2a520e2106122082),(1334,p 0x1084)] [])
theorem t157930_ok : checkTreeNode 11 72 12 [1,0,6,4,11,7,2,0,3,5] [] [] t157930 = true := by
  decide +kernel
def t157929 : CertTree := (.advance 0 2 t188406)
theorem t157929_ok : checkTreeNode 11 72 12 [1,11,6,4,0,7,2,0,3,5] [] [] t157929 = true := by
  dsimp only [t157929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188406_ok]
  decide +kernel
def t157928 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157928_ok : checkTreeNode 11 72 12 [1,0,6,4,0,7,2,0,3,5] [11] [] t157928 = true := by
  decide +kernel
def t157927 : CertTree := (.branch false t188403 [(2,t188404),(7,t188405)])
theorem t157927_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,2,0,3,5] [] [] t157927 = true := by
  dsimp only [t157927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188403_ok,t188404_ok,t188405_ok]
  decide +kernel
def t157926 : CertTree := (.branch false t188400 [(4,t188401),(7,t188402)])
theorem t157926_ok : checkTreeNode 11 72 12 [1,6,10,4,0,9,2,0,3,5] [] [] t157926 = true := by
  dsimp only [t157926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188400_ok,t188401_ok,t188402_ok]
  decide +kernel
def t157925 : CertTree := (.conflictDup 4 6 7 10)
theorem t157925_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,2,11,3,5] [] [] t157925 = true := by
  decide +kernel
def t157924 : CertTree := (.conflictDup 1 4 4 7)
theorem t157924_ok : checkTreeNode 11 72 12 [1,6,11,4,9,10,2,0,3,5] [] [] t157924 = true := by
  decide +kernel
def t157923 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157923_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,2,0,3,5] [11] [] t157923 = true := by
  decide +kernel
def t157922 : CertTree := (.conflictDup 2 4 7 9)
theorem t157922_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,2,11,3,5] [] [] t157922 = true := by
  decide +kernel
def t157921 : CertTree := (.conflictDup 3 5 5 7)
theorem t157921_ok : checkTreeNode 11 72 12 [1,6,10,4,9,11,2,0,3,5] [] [] t157921 = true := by
  decide +kernel
def t157920 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157920_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,2,0,3,5] [11] [] t157920 = true := by
  decide +kernel
def t157919 : CertTree := (.conflictDup 1 4 7 10)
theorem t157919_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,2,11,3,5] [] [] t157919 = true := by
  decide +kernel
def t157918 : CertTree := (.conflictDup 1 3 3 5)
theorem t157918_ok : checkTreeNode 11 72 12 [1,6,9,4,11,10,2,0,3,5] [] [] t157918 = true := by
  decide +kernel
def t157917 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157917_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,2,0,3,5] [11] [] t157917 = true := by
  decide +kernel
def t157916 : CertTree := (.conflictDup 1 4 7 10)
theorem t157916_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,2,11,3,5] [] [] t157916 = true := by
  decide +kernel
def t157915 : CertTree := (.conflictDup 2 4 5 7)
theorem t157915_ok : checkTreeNode 11 72 12 [1,6,9,4,10,11,2,0,3,5] [] [] t157915 = true := by
  decide +kernel
def t157914 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157914_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,2,0,3,5] [11] [] t157914 = true := by
  decide +kernel
def t157913 : CertTree := (.advance 2 4 t188399)
theorem t157913_ok : checkTreeNode 11 72 12 [1,10,8,4,0,5,2,0,3,6] [] [] t157913 = true := by
  dsimp only [t157913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188399_ok]
  decide +kernel
def t157912 : CertTree := (.advance 3 5 t188398)
theorem t157912_ok : checkTreeNode 11 72 12 [1,5,0,4,8,9,2,0,3,7] [] [] t157912 = true := by
  dsimp only [t157912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188398_ok]
  decide +kernel
def t157911 : CertTree := (.branch false t188395 [(2,t188396),(7,t188397)])
theorem t157911_ok : checkTreeNode 11 72 12 [1,5,0,4,10,7,2,0,3,8] [] [] t157911 = true := by
  dsimp only [t157911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188395_ok,t188396_ok,t188397_ok]
  decide +kernel
def t157910 : CertTree := (.branch false t188392 [(4,t188393),(7,t188394)])
theorem t157910_ok : checkTreeNode 11 72 12 [1,5,10,4,0,7,2,0,3,8] [] [] t157910 = true := by
  dsimp only [t157910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188392_ok,t188393_ok,t188394_ok]
  decide +kernel
def t120987 : CertTree := (.branch false t157928 [(1,t157929),(4,t157930),(7,t157931)])
theorem t120987_ok : checkTreeNode 11 72 11 [1,0,6,4,0,7,2,0,3,5] [] [] t120987 = true := by
  dsimp only [t120987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157928_ok,t157929_ok,t157930_ok,t157931_ok]
  decide +kernel
def t120986 : CertTree := (.conflictDup 5 7 7 9)
theorem t120986_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,2,9,3,5] [] [] t120986 = true := by
  decide +kernel
def t120985 : CertTree := (.conflictDup 3 5 6 9)
theorem t120985_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,2,9,3,5] [] [] t120985 = true := by
  decide +kernel
def t120984 : CertTree := (.conflictDup 0 3 7 10)
theorem t120984_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,2,9,3,5] [] [] t120984 = true := by
  decide +kernel
def t120983 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120983_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,2,9,3,5] [10] [] t120983 = true := by
  decide +kernel
def t120982 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t120982_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,2,10,3,5] [] [] t120982 = true := by
  decide +kernel
def t120981 : CertTree := (.advance 5 7 t157927)
theorem t120981_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,2,0,3,5] [] [] t120981 = true := by
  dsimp only [t120981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157927_ok]
  decide +kernel
def t120980 : CertTree := (.advance 5 7 t157926)
theorem t120980_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,2,0,3,5] [] [] t120980 = true := by
  dsimp only [t120980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157926_ok]
  decide +kernel
def t120979 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t120979_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,2,0,3,5] [10] [] t120979 = true := by
  decide +kernel
def t120978 : CertTree := (.conflictDup 3 5 7 9)
theorem t120978_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,2,10,3,5] [] [] t120978 = true := by
  decide +kernel
def t120977 : CertTree := (.branch false t157923 [(2,t157924),(7,t157925)])
theorem t120977_ok : checkTreeNode 11 72 11 [1,6,0,4,9,10,2,0,3,5] [] [] t120977 = true := by
  dsimp only [t120977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157923_ok,t157924_ok,t157925_ok]
  decide +kernel
def t120976 : CertTree := (.branch false t157920 [(5,t157921),(7,t157922)])
theorem t120976_ok : checkTreeNode 11 72 11 [1,6,10,4,9,0,2,0,3,5] [] [] t120976 = true := by
  dsimp only [t120976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157920_ok,t157921_ok,t157922_ok]
  decide +kernel
def t120975 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t120975_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,2,0,3,5] [10] [] t120975 = true := by
  decide +kernel
def t120974 : CertTree := (.conflictDup 2 4 7 9)
theorem t120974_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,2,10,3,5] [] [] t120974 = true := by
  decide +kernel
def t120973 : CertTree := (.branch false t157917 [(4,t157918),(7,t157919)])
theorem t120973_ok : checkTreeNode 11 72 11 [1,6,9,4,0,10,2,0,3,5] [] [] t120973 = true := by
  dsimp only [t120973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157917_ok,t157918_ok,t157919_ok]
  decide +kernel
def t120972 : CertTree := (.branch false t157914 [(5,t157915),(7,t157916)])
theorem t120972_ok : checkTreeNode 11 72 11 [1,6,9,4,10,0,2,0,3,5] [] [] t120972 = true := by
  dsimp only [t120972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157914_ok,t157915_ok,t157916_ok]
  decide +kernel
def t120971 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t120971_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,2,0,3,5] [10] [] t120971 = true := by
  decide +kernel
def t120970 : CertTree := (.conflictDup 2 4 6 8)
theorem t120970_ok : checkTreeNode 11 72 11 [1,0,8,4,0,5,2,10,3,6] [] [] t120970 = true := by
  decide +kernel
def t120969 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t120969_ok : checkTreeNode 11 72 11 [1,0,8,4,10,5,2,0,3,6] [] [] t120969 = true := by
  decide +kernel
def t120968 : CertTree := (.advance 0 2 t157913)
theorem t120968_ok : checkTreeNode 11 72 11 [1,10,8,4,0,5,2,0,3,6] [] [] t120968 = true := by
  dsimp only [t120968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157913_ok]
  decide +kernel
def t120967 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t120967_ok : checkTreeNode 11 72 11 [1,0,8,4,0,5,2,0,3,6] [10] [] t120967 = true := by
  decide +kernel
def t120966 : CertTree := (.advance 5 7 t157912)
theorem t120966_ok : checkTreeNode 11 72 11 [1,5,0,4,8,9,2,0,3,7] [] [] t120966 = true := by
  dsimp only [t120966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157912_ok]
  decide +kernel
def t120965 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120965_ok : checkTreeNode 11 72 11 [1,5,0,4,0,7,2,10,3,8] [] [] t120965 = true := by
  decide +kernel
def t120964 : CertTree := (.advance 8 10 t157911)
theorem t120964_ok : checkTreeNode 11 72 11 [1,5,0,4,10,7,2,0,3,8] [] [] t120964 = true := by
  dsimp only [t120964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157911_ok]
  decide +kernel
def t120963 : CertTree := (.advance 8 10 t157910)
theorem t120963_ok : checkTreeNode 11 72 11 [1,5,10,4,0,7,2,0,3,8] [] [] t120963 = true := by
  dsimp only [t120963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157910_ok]
  decide +kernel
def t120962 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120962_ok : checkTreeNode 11 72 11 [1,5,0,4,0,7,2,0,3,8] [10] [] t120962 = true := by
  decide +kernel
def t82427 : CertTree := (.conflictDup 2 5 7 10)
theorem t82427_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,2,9,3,5] [] [] t82427 = true := by
  decide +kernel
def t82426 : CertTree := (.conflictDup 2 4 5 7)
theorem t82426_ok : checkTreeNode 11 72 10 [1,0,7,4,6,9,2,0,3,5] [] [] t82426 = true := by
  decide +kernel
def t82425 : CertTree := (.conflictDup 0 2 3 5)
theorem t82425_ok : checkTreeNode 11 72 10 [1,9,7,4,6,0,2,0,3,5] [] [] t82425 = true := by
  decide +kernel
def t82424 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82424_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,2,0,3,5] [9] [] t82424 = true := by
  decide +kernel
def t82423 : CertTree := (.advance 2 4 t120987)
theorem t82423_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,2,0,3,5] [] [] t82423 = true := by
  dsimp only [t82423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120987_ok]
  decide +kernel
def t82422 : CertTree := (.conflictDup 2 5 7 10)
theorem t82422_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,2,9,3,5] [] [] t82422 = true := by
  decide +kernel
def t82421 : CertTree := (.conflictDup 3 5 5 7)
theorem t82421_ok : checkTreeNode 11 72 10 [1,0,6,4,7,9,2,0,3,5] [] [] t82421 = true := by
  decide +kernel
def t82420 : CertTree := (.conflictDup 0 2 2 4)
theorem t82420_ok : checkTreeNode 11 72 10 [1,9,6,4,7,0,2,0,3,5] [] [] t82420 = true := by
  decide +kernel
def t82419 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82419_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,2,0,3,5] [9] [] t82419 = true := by
  decide +kernel
def t82418 : CertTree := (.branch false t120983 [(2,t120984),(4,t120985),(5,t120986)])
theorem t82418_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,2,9,3,5] [] [] t82418 = true := by
  dsimp only [t82418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120983_ok,t120984_ok,t120985_ok,t120986_ok]
  decide +kernel
def t82417 : CertTree := (.branch false t120979 [(2,t120980),(4,t120981),(7,t120982)])
theorem t82417_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,2,0,3,5] [] [] t82417 = true := by
  dsimp only [t82417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120979_ok,t120980_ok,t120981_ok,t120982_ok]
  decide +kernel
def t82416 : CertTree := (.branch false t120975 [(2,t120976),(5,t120977),(7,t120978)])
theorem t82416_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,2,0,3,5] [] [] t82416 = true := by
  dsimp only [t82416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120975_ok,t120976_ok,t120977_ok,t120978_ok]
  decide +kernel
def t82415 : CertTree := (.branch false t120971 [(4,t120972),(5,t120973),(7,t120974)])
theorem t82415_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,2,0,3,5] [] [] t82415 = true := by
  dsimp only [t82415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120971_ok,t120972_ok,t120973_ok,t120974_ok]
  decide +kernel
def t82414 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t82414_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,2,0,3,5] [9] [] t82414 = true := by
  decide +kernel
def t82413 : CertTree := (.branch false t120967 [(1,t120968),(4,t120969),(7,t120970)])
theorem t82413_ok : checkTreeNode 11 72 10 [1,0,8,4,0,5,2,0,3,6] [] [] t82413 = true := by
  dsimp only [t82413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120967_ok,t120968_ok,t120969_ok,t120970_ok]
  decide +kernel
def t82412 : CertTree := (.conflictDup 3 5 7 9)
theorem t82412_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,2,9,3,7] [] [] t82412 = true := by
  decide +kernel
def t82411 : CertTree := (.advance 8 10 t120966)
theorem t82411_ok : checkTreeNode 11 72 10 [1,5,0,4,8,9,2,0,3,7] [] [] t82411 = true := by
  dsimp only [t82411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120966_ok]
  decide +kernel
def t82410 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t82410_ok : checkTreeNode 11 72 10 [1,5,9,4,8,0,2,0,3,7] [] [] t82410 = true := by
  decide +kernel
def t82409 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82409_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,2,0,3,7] [9] [] t82409 = true := by
  decide +kernel
def t82408 : CertTree := (.conflictDup 2 4 7 9)
theorem t82408_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,2,9,3,7] [] [] t82408 = true := by
  decide +kernel
def t82407 : CertTree := (.dual 4 [(1,p 0x132507162948),(2,p 0x294a)] [])
theorem t82407_ok : checkTreeNode 11 72 10 [1,5,8,4,0,9,2,0,3,7] [] [] t82407 = true := by
  decide +kernel
def t82406 : CertTree := (.conflictDup 1 3 3 5)
theorem t82406_ok : checkTreeNode 11 72 10 [1,5,8,4,9,0,2,0,3,7] [] [] t82406 = true := by
  decide +kernel
def t82405 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t82405_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,2,0,3,7] [9] [] t82405 = true := by
  decide +kernel
def t82404 : CertTree := (.branch false t120962 [(2,t120963),(4,t120964),(7,t120965)])
theorem t82404_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,2,0,3,8] [] [] t82404 = true := by
  dsimp only [t82404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120962_ok,t120963_ok,t120964_ok,t120965_ok]
  decide +kernel
def t48585 : CertTree := (.branch false t82424 [(1,t82425),(5,t82426),(7,t82427)])
theorem t48585_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,2,0,3,5] [] [] t48585 = true := by
  dsimp only [t48585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82424_ok,t82425_ok,t82426_ok,t82427_ok]
  decide +kernel
def t48584 : CertTree := (.advance 5 7 t82423)
theorem t48584_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,2,0,3,5] [] [] t48584 = true := by
  dsimp only [t48584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82423_ok]
  decide +kernel
def t48583 : CertTree := (.branch false t82419 [(1,t82420),(5,t82421),(7,t82422)])
theorem t48583_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,2,0,3,5] [] [] t48583 = true := by
  dsimp only [t48583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82419_ok,t82420_ok,t82421_ok,t82422_ok]
  decide +kernel
def t48582 : CertTree := (.branch false t82414 [(2,t82415),(4,t82416),(5,t82417),(7,t82418)])
theorem t48582_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,2,0,3,5] [] [] t48582 = true := by
  dsimp only [t48582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82414_ok,t82415_ok,t82416_ok,t82417_ok,t82418_ok]
  decide +kernel
def t48581 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t48581_ok : checkTreeNode 11 72 9 [1,0,0,4,0,5,2,8,3,6] [] [] t48581 = true := by
  decide +kernel
def t48580 : CertTree := (.dual 9998 [(833,p 0x2a520e29061282884107922082),(2500,p 0x38a1082)] [])
theorem t48580_ok : checkTreeNode 11 72 9 [1,0,0,4,8,5,2,0,3,6] [] [] t48580 = true := by
  decide +kernel
def t48579 : CertTree := (.advance 8 10 t82413)
theorem t48579_ok : checkTreeNode 11 72 9 [1,0,8,4,0,5,2,0,3,6] [] [] t48579 = true := by
  dsimp only [t48579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82413_ok]
  decide +kernel
def t48578 : CertTree := (.conflictDup 0 2 8 10)
theorem t48578_ok : checkTreeNode 11 72 9 [1,8,0,4,0,5,2,0,3,6] [] [] t48578 = true := by
  decide +kernel
def t48577 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t48577_ok : checkTreeNode 11 72 9 [1,0,0,4,0,5,2,0,3,6] [8] [] t48577 = true := by
  decide +kernel
def t48576 : CertTree := (.conflictDup 6 8 8 10)
theorem t48576_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,2,8,3,7] [] [] t48576 = true := by
  decide +kernel
def t48575 : CertTree := (.conflictDup 5 7 8 10)
theorem t48575_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,2,0,3,7] [] [] t48575 = true := by
  decide +kernel
def t48574 : CertTree := (.branch false t82409 [(2,t82410),(5,t82411),(7,t82412)])
theorem t48574_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,2,0,3,7] [] [] t48574 = true := by
  dsimp only [t48574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82409_ok,t82410_ok,t82411_ok,t82412_ok]
  decide +kernel
def t48573 : CertTree := (.branch false t82405 [(4,t82406),(5,t82407),(7,t82408)])
theorem t48573_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,2,0,3,7] [] [] t48573 = true := by
  dsimp only [t48573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82405_ok,t82406_ok,t82407_ok,t82408_ok]
  decide +kernel
def t48572 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48572_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,2,0,3,7] [8] [] t48572 = true := by
  decide +kernel
def t48571 : CertTree := (.advance 5 7 t82404)
theorem t48571_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,2,0,3,8] [] [] t48571 = true := by
  dsimp only [t48571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82404_ok]
  decide +kernel
def t48570 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t48570_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,2,8,3,0] [] [] t48570 = true := by
  decide +kernel
def t48569 : CertTree := (.dual 9999 [(577,p 0xa94a495290714830a4144a083c718838c2),(192,p 0x54a524a9483894184a0a2c418820c2)] [])
theorem t48569_ok : checkTreeNode 11 72 9 [1,5,0,4,8,7,2,0,3,0] [] [] t48569 = true := by
  decide +kernel
def t48568 : CertTree := (.dual 10003 [(417,p 0xa94a49529071483111ca40e51862883142),(833,p 0x1529492a4a0e25061e3148),(5417,p 0x5294)] [])
theorem t48568_ok : checkTreeNode 11 72 9 [1,5,8,4,0,7,2,0,3,0] [] [] t48568 = true := by
  decide +kernel
def t48567 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t48567_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,2,0,3,0] [8] [] t48567 = true := by
  decide +kernel
def t48566 : CertTree := (.conflictDup 3 5 8 10)
theorem t48566_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,2,0,3,8] [] [] t48566 = true := by
  decide +kernel
def t48565 : CertTree := (.conflictDup 3 5 7 9)
theorem t48565_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,2,8,3,0] [] [] t48565 = true := by
  decide +kernel
def t48564 : CertTree := (.dual 9999 [(577,p 0xa94a495290714830a4144a083c718838c2),(192,p 0x54a524a9483894184a0a2c418820c2)] [])
theorem t48564_ok : checkTreeNode 11 72 9 [1,5,0,4,7,8,2,0,3,0] [] [] t48564 = true := by
  decide +kernel
def t48563 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48563_ok : checkTreeNode 11 72 9 [1,5,8,4,7,0,2,0,3,0] [] [] t48563 = true := by
  decide +kernel
def t48562 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48562_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,2,0,3,0] [8] [] t48562 = true := by
  decide +kernel
def t24546 : CertTree := (.conflictDup 3 5 7 9)
theorem t24546_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,2,7,3,5] [] [] t24546 = true := by
  decide +kernel
def t24545 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t24545_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,2,0,3,5] [] [] t24545 = true := by
  decide +kernel
def t24544 : CertTree := (.advance 8 10 t48585)
theorem t24544_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,2,0,3,5] [] [] t24544 = true := by
  dsimp only [t24544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48585_ok]
  decide +kernel
def t24543 : CertTree := (.conflictDup 0 2 8 10)
theorem t24543_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,2,0,3,5] [] [] t24543 = true := by
  decide +kernel
def t24542 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t24542_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,2,0,3,5] [7] [] t24542 = true := by
  decide +kernel
def t24541 : CertTree := (.conflictDup 2 4 7 9)
theorem t24541_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,2,7,3,5] [] [] t24541 = true := by
  decide +kernel
def t24540 : CertTree := (.advance 8 10 t48584)
theorem t24540_ok : checkTreeNode 11 72 8 [1,0,6,4,0,7,2,0,3,5] [] [] t24540 = true := by
  dsimp only [t24540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48584_ok]
  decide +kernel
def t24539 : CertTree := (.advance 8 10 t48583)
theorem t24539_ok : checkTreeNode 11 72 8 [1,0,6,4,7,0,2,0,3,5] [] [] t24539 = true := by
  dsimp only [t24539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48583_ok]
  decide +kernel
def t24538 : CertTree := (.conflictDup 0 2 8 10)
theorem t24538_ok : checkTreeNode 11 72 8 [1,7,6,4,0,0,2,0,3,5] [] [] t24538 = true := by
  decide +kernel
def t24537 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24537_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,2,0,3,5] [7] [] t24537 = true := by
  decide +kernel
def t24536 : CertTree := (.advance 8 10 t48582)
theorem t24536_ok : checkTreeNode 11 72 8 [1,6,0,4,0,0,2,0,3,5] [] [] t24536 = true := by
  dsimp only [t24536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48582_ok]
  decide +kernel
def t24535 : CertTree := (.branch false t48577 [(1,t48578),(2,t48579),(4,t48580),(7,t48581)])
theorem t24535_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,2,0,3,6] [] [] t24535 = true := by
  dsimp only [t24535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48577_ok,t48578_ok,t48579_ok,t48580_ok,t48581_ok]
  decide +kernel
def t24534 : CertTree := (.branch false t48572 [(2,t48573),(4,t48574),(5,t48575),(7,t48576)])
theorem t24534_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,2,0,3,7] [] [] t24534 = true := by
  dsimp only [t24534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48572_ok,t48573_ok,t48574_ok,t48575_ok,t48576_ok]
  decide +kernel
def t24533 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99e294824418820c2),(3333,p 0xa528294a)] [])
theorem t24533_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,2,7,3,0] [] [] t24533 = true := by
  decide +kernel
def t24532 : CertTree := (.branch false t48567 [(2,t48568),(4,t48569),(7,t48570),(9,t48571)])
theorem t24532_ok : checkTreeNode 11 72 8 [1,5,0,4,0,7,2,0,3,0] [] [] t24532 = true := by
  dsimp only [t24532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48567_ok,t48568_ok,t48569_ok,t48570_ok,t48571_ok]
  decide +kernel
def t24531 : CertTree := (.branch false t48562 [(2,t48563),(5,t48564),(7,t48565),(9,t48566)])
theorem t24531_ok : checkTreeNode 11 72 8 [1,5,0,4,7,0,2,0,3,0] [] [] t24531 = true := by
  dsimp only [t24531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48562_ok,t48563_ok,t48564_ok,t48565_ok,t48566_ok]
  decide +kernel
def t24530 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24530_ok : checkTreeNode 11 72 8 [1,5,7,4,0,0,2,0,3,0] [] [] t24530 = true := by
  decide +kernel
def t24529 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t24529_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,2,0,3,0] [7] [] t24529 = true := by
  decide +kernel
def t9843 : CertTree := (.conflictDup 6 8 8 10)
theorem t9843_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,2,6,3,5] [] [] t9843 = true := by
  decide +kernel
def t9842 : CertTree := (.conflictDup 5 7 8 10)
theorem t9842_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,2,0,3,5] [] [] t9842 = true := by
  decide +kernel
def t9841 : CertTree := (.branch false t24542 [(1,t24543),(2,t24544),(5,t24545),(7,t24546)])
theorem t9841_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,2,0,3,5] [] [] t9841 = true := by
  dsimp only [t9841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24542_ok,t24543_ok,t24544_ok,t24545_ok,t24546_ok]
  decide +kernel
def t9840 : CertTree := (.branch false t24537 [(1,t24538),(4,t24539),(5,t24540),(7,t24541)])
theorem t9840_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,2,0,3,5] [] [] t9840 = true := by
  dsimp only [t9840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24537_ok,t24538_ok,t24539_ok,t24540_ok,t24541_ok]
  decide +kernel
def t9839 : CertTree := (.advance 0 2 t24536)
theorem t9839_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,2,0,3,5] [] [] t9839 = true := by
  dsimp only [t9839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24536_ok]
  decide +kernel
def t9838 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t9838_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,2,0,3,5] [6] [] t9838 = true := by
  decide +kernel
def t9837 : CertTree := (.advance 5 7 t24535)
theorem t9837_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,2,0,3,6] [] [] t9837 = true := by
  dsimp only [t9837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24535_ok]
  decide +kernel
def t9836 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9836_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,2,6,3,0] [] [] t9836 = true := by
  decide +kernel
def t9835 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t9835_ok : checkTreeNode 11 72 7 [1,0,0,4,6,5,2,0,3,0] [] [] t9835 = true := by
  decide +kernel
def t9834 : CertTree := (.dual 50 [(2,p 0x1529492a520e29061e39481ca3162882),(4,p 0x1529492a520e25061e394814a3122082),(5,p 0x1529490a1082)] [])
theorem t9834_ok : checkTreeNode 11 72 7 [1,0,6,4,0,5,2,0,3,0] [] [] t9834 = true := by
  decide +kernel
def t9833 : CertTree := (.conflictDup 0 2 5 7)
theorem t9833_ok : checkTreeNode 11 72 7 [1,6,0,4,0,5,2,0,3,0] [] [] t9833 = true := by
  decide +kernel
def t9832 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9832_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,2,0,3,0] [6] [] t9832 = true := by
  decide +kernel
def t9831 : CertTree := (.conflictDup 3 5 8 10)
theorem t9831_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,2,0,3,6] [] [] t9831 = true := by
  decide +kernel
def t9830 : CertTree := (.conflictDup 3 5 7 9)
theorem t9830_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,2,6,3,0] [] [] t9830 = true := by
  decide +kernel
def t9829 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t9829_ok : checkTreeNode 11 72 7 [1,0,0,4,5,6,2,0,3,0] [] [] t9829 = true := by
  decide +kernel
def t9828 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9828_ok : checkTreeNode 11 72 7 [1,0,6,4,5,0,2,0,3,0] [] [] t9828 = true := by
  decide +kernel
def t9827 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t9827_ok : checkTreeNode 11 72 7 [1,6,0,4,5,0,2,0,3,0] [] [] t9827 = true := by
  decide +kernel
def t9826 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t9826_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,2,0,3,0] [6] [] t9826 = true := by
  decide +kernel
def t9825 : CertTree := (.conflictDup 2 4 8 10)
theorem t9825_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,2,0,3,6] [] [] t9825 = true := by
  decide +kernel
def t9824 : CertTree := (.conflictDup 2 4 7 9)
theorem t9824_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,2,6,3,0] [] [] t9824 = true := by
  decide +kernel
def t9823 : CertTree := (.dual 50 [(2,p 0x1529492a520e29061e39481ca3162882),(4,p 0x1529492a520e25061e394814a3122082),(5,p 0x1529490a1082)] [])
theorem t9823_ok : checkTreeNode 11 72 7 [1,0,5,4,0,6,2,0,3,0] [] [] t9823 = true := by
  decide +kernel
def t9822 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9822_ok : checkTreeNode 11 72 7 [1,0,5,4,6,0,2,0,3,0] [] [] t9822 = true := by
  decide +kernel
def t9821 : CertTree := (.dual 10 [(1,p 0x54a524992838f3c52902946),(3,p 0xa94a49121071e294a),(2,p 0xa528294a)] [])
theorem t9821_ok : checkTreeNode 11 72 7 [1,6,5,4,0,0,2,0,3,0] [] [] t9821 = true := by
  decide +kernel
def t9820 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9820_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,2,0,3,0] [6] [] t9820 = true := by
  decide +kernel
def t9819 : CertTree := (.branch false t24529 [(2,t24530),(4,t24531),(5,t24532),(7,t24533),(9,t24534)])
theorem t9819_ok : checkTreeNode 11 72 7 [1,5,0,4,0,0,2,0,3,0] [] [] t9819 = true := by
  dsimp only [t9819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24529_ok,t24530_ok,t24531_ok,t24532_ok,t24533_ok,t24534_ok]
  decide +kernel
def t3039 : CertTree := (.branch false t9838 [(1,t9839),(2,t9840),(4,t9841),(5,t9842),(7,t9843)])
theorem t3039_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,2,0,3,5] [] [] t3039 = true := by
  dsimp only [t3039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9838_ok,t9839_ok,t9840_ok,t9841_ok,t9842_ok,t9843_ok]
  decide +kernel
def t3038 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t3038_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,2,5,3,0] [] [] t3038 = true := by
  decide +kernel
def t3037 : CertTree := (.branch false t9832 [(1,t9833),(2,t9834),(4,t9835),(7,t9836),(9,t9837)])
theorem t3037_ok : checkTreeNode 11 72 6 [1,0,0,4,0,5,2,0,3,0] [] [] t3037 = true := by
  dsimp only [t3037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9832_ok,t9833_ok,t9834_ok,t9835_ok,t9836_ok,t9837_ok]
  decide +kernel
def t3036 : CertTree := (.branch false t9826 [(1,t9827),(2,t9828),(5,t9829),(7,t9830),(9,t9831)])
theorem t3036_ok : checkTreeNode 11 72 6 [1,0,0,4,5,0,2,0,3,0] [] [] t3036 = true := by
  dsimp only [t3036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9826_ok,t9827_ok,t9828_ok,t9829_ok,t9830_ok,t9831_ok]
  decide +kernel
def t3035 : CertTree := (.branch false t9820 [(1,t9821),(4,t9822),(5,t9823),(7,t9824),(9,t9825)])
theorem t3035_ok : checkTreeNode 11 72 6 [1,0,5,4,0,0,2,0,3,0] [] [] t3035 = true := by
  dsimp only [t3035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9820_ok,t9821_ok,t9822_ok,t9823_ok,t9824_ok,t9825_ok]
  decide +kernel
def t3034 : CertTree := (.advance 0 2 t9819)
theorem t3034_ok : checkTreeNode 11 72 6 [1,5,0,4,0,0,2,0,3,0] [] [] t3034 = true := by
  dsimp only [t3034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9819_ok]
  decide +kernel
def t3033 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t3033_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,2,0,3,0] [5] [] t3033 = true := by
  decide +kernel
def t663 : CertTree := (.branch false t3033 [(1,t3034),(2,t3035),(4,t3036),(5,t3037),(7,t3038),(9,t3039)])
theorem t663_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,2,0,3,0] [] [] t663 = true := by
  dsimp only [t663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3033_ok,t3034_ok,t3035_ok,t3036_ok,t3037_ok,t3038_ok,t3039_ok]
  decide +kernel
end Pure11L72
