import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220554 : CertTree := (.conflictDup 2 4 7 9)
theorem t220554_ok : checkTreeNode 11 72 15 [1,7,2,14,6,5,13,4,12,3] [] [] t220554 = true := by
  decide +kernel
def t220553 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t220553_ok : checkTreeNode 11 72 15 [1,7,2,0,6,5,13,4,12,3] [14] [] t220553 = true := by
  decide +kernel
def t208219 : CertTree := (.branch false t220553 [(3,t220554)])
theorem t208219_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,13,4,12,3] [] [] t208219 = true := by
  dsimp only [t208219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220553_ok,t220554_ok]
  decide +kernel
def t208218 : CertTree := (.conflictDup 2 4 8 10)
theorem t208218_ok : checkTreeNode 11 72 14 [1,7,2,13,6,5,0,4,12,3] [] [] t208218 = true := by
  decide +kernel
def t208217 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t208217_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,0,4,12,3] [13] [] t208217 = true := by
  decide +kernel
def t208216 : CertTree := (.conflictDup 6 8 8 10)
theorem t208216_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,12,4,13,3] [] [] t208216 = true := by
  decide +kernel
def t208215 : CertTree := (.conflictDup 2 5 5 8)
theorem t208215_ok : checkTreeNode 11 72 14 [1,7,2,13,6,5,12,4,0,3] [] [] t208215 = true := by
  decide +kernel
def t208214 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208214_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,12,4,0,3] [13] [] t208214 = true := by
  decide +kernel
def t208213 : CertTree := (.conflictDup 5 7 7 10)
theorem t208213_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,13,4,12,3] [] [] t208213 = true := by
  decide +kernel
def t208212 : CertTree := (.conflictDup 2 4 8 10)
theorem t208212_ok : checkTreeNode 11 72 14 [1,7,2,13,5,6,0,4,12,3] [] [] t208212 = true := by
  decide +kernel
def t208211 : CertTree := (.dual 10 [(1,p 0x890730839468c41852082902)] [])
theorem t208211_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,0,4,12,3] [13] [] t208211 = true := by
  decide +kernel
def t208210 : CertTree := (.conflictDup 6 8 8 10)
theorem t208210_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,12,4,13,3] [] [] t208210 = true := by
  decide +kernel
def t208209 : CertTree := (.conflictDup 1 4 5 8)
theorem t208209_ok : checkTreeNode 11 72 14 [1,7,2,13,5,6,12,4,0,3] [] [] t208209 = true := by
  decide +kernel
def t208208 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t208208_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,12,4,0,3] [13] [] t208208 = true := by
  decide +kernel
def t184962 : CertTree := (.branch false t208217 [(3,t208218),(6,t208219)])
theorem t184962_ok : checkTreeNode 11 72 13 [1,7,2,0,6,5,0,4,12,3] [] [] t184962 = true := by
  dsimp only [t184962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208217_ok,t208218_ok,t208219_ok]
  decide +kernel
def t184961 : CertTree := (.branch false t208214 [(3,t208215),(8,t208216)])
theorem t184961_ok : checkTreeNode 11 72 13 [1,7,2,0,6,5,12,4,0,3] [] [] t184961 = true := by
  dsimp only [t184961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208214_ok,t208215_ok,t208216_ok]
  decide +kernel
def t184960 : CertTree := (.dual 6 [(1,p 0x2a525044839841ca)] [])
theorem t184960_ok : checkTreeNode 11 72 13 [1,7,2,12,6,5,0,4,0,3] [] [] t184960 = true := by
  decide +kernel
def t184959 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t184959_ok : checkTreeNode 11 72 13 [1,7,2,0,6,5,0,4,0,3] [12] [] t184959 = true := by
  decide +kernel
def t184958 : CertTree := (.conflictDup 5 7 7 10)
theorem t184958_ok : checkTreeNode 11 72 13 [1,6,2,0,11,5,12,4,10,3] [] [] t184958 = true := by
  decide +kernel
def t184957 : CertTree := (.conflictDup 2 4 7 9)
theorem t184957_ok : checkTreeNode 11 72 13 [1,6,2,12,11,5,0,4,10,3] [] [] t184957 = true := by
  decide +kernel
def t184956 : CertTree := (.dual 2 [(1,p 0x2107122106)] [])
theorem t184956_ok : checkTreeNode 11 72 13 [1,6,2,0,11,5,0,4,10,3] [12] [] t184956 = true := by
  decide +kernel
def t184955 : CertTree := (.conflictDup 5 7 8 10)
theorem t184955_ok : checkTreeNode 11 72 13 [1,6,2,0,11,5,10,4,12,3] [] [] t184955 = true := by
  decide +kernel
def t184954 : CertTree := (.conflictDup 2 4 6 8)
theorem t184954_ok : checkTreeNode 11 72 13 [1,6,2,12,11,5,10,4,0,3] [] [] t184954 = true := by
  decide +kernel
def t184953 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184953_ok : checkTreeNode 11 72 13 [1,6,2,0,11,5,10,4,0,3] [12] [] t184953 = true := by
  decide +kernel
def t184952 : CertTree := (.conflictDup 4 6 8 10)
theorem t184952_ok : checkTreeNode 11 72 13 [1,6,2,11,10,5,0,4,12,3] [] [] t184952 = true := by
  decide +kernel
def t184951 : CertTree := (.conflictDup 3 5 5 8)
theorem t184951_ok : checkTreeNode 11 72 13 [1,6,2,11,10,5,12,4,0,3] [] [] t184951 = true := by
  decide +kernel
def t184950 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184950_ok : checkTreeNode 11 72 13 [1,6,2,11,10,5,0,4,0,3] [12] [] t184950 = true := by
  decide +kernel
def t184949 : CertTree := (.branch false t208211 [(3,t208212),(6,t208213)])
theorem t184949_ok : checkTreeNode 11 72 13 [1,7,2,0,5,6,0,4,12,3] [] [] t184949 = true := by
  dsimp only [t184949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208211_ok,t208212_ok,t208213_ok]
  decide +kernel
def t184948 : CertTree := (.branch false t208208 [(3,t208209),(8,t208210)])
theorem t184948_ok : checkTreeNode 11 72 13 [1,7,2,0,5,6,12,4,0,3] [] [] t184948 = true := by
  dsimp only [t184948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208208_ok,t208209_ok,t208210_ok]
  decide +kernel
def t184947 : CertTree := (.dual 6 [(1,p 0x2a525044839841ca)] [])
theorem t184947_ok : checkTreeNode 11 72 13 [1,7,2,12,5,6,0,4,0,3] [] [] t184947 = true := by
  decide +kernel
def t184946 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t184946_ok : checkTreeNode 11 72 13 [1,7,2,0,5,6,0,4,0,3] [12] [] t184946 = true := by
  decide +kernel
def t184945 : CertTree := (.conflictDup 4 6 7 10)
theorem t184945_ok : checkTreeNode 11 72 13 [1,6,2,0,5,12,11,4,10,3] [] [] t184945 = true := by
  decide +kernel
def t184944 : CertTree := (.conflictDup 3 5 7 10)
theorem t184944_ok : checkTreeNode 11 72 13 [1,6,2,12,5,0,11,4,10,3] [] [] t184944 = true := by
  decide +kernel
def t184943 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184943_ok : checkTreeNode 11 72 13 [1,6,2,0,5,0,11,4,10,3] [12] [] t184943 = true := by
  decide +kernel
def t184942 : CertTree := (.conflictDup 4 6 6 8)
theorem t184942_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,12,4,10,3] [] [] t184942 = true := by
  decide +kernel
def t184941 : CertTree := (.conflictDup 3 5 7 10)
theorem t184941_ok : checkTreeNode 11 72 13 [1,6,2,12,5,11,0,4,10,3] [] [] t184941 = true := by
  decide +kernel
def t184940 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t184940_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,0,4,10,3] [12] [] t184940 = true := by
  decide +kernel
def t184939 : CertTree := (.conflictDup 4 6 7 9)
theorem t184939_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,10,4,12,3] [] [] t184939 = true := by
  decide +kernel
def t184938 : CertTree := (.conflictDup 2 4 6 8)
theorem t184938_ok : checkTreeNode 11 72 13 [1,6,2,12,5,11,10,4,0,3] [] [] t184938 = true := by
  decide +kernel
def t184937 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184937_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,10,4,0,3] [12] [] t184937 = true := by
  decide +kernel
def t152991 : CertTree := (.branch false t184959 [(3,t184960),(6,t184961),(8,t184962)])
theorem t152991_ok : checkTreeNode 11 72 12 [1,7,2,0,6,5,0,4,0,3] [] [] t152991 = true := by
  dsimp only [t152991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184959_ok,t184960_ok,t184961_ok,t184962_ok]
  decide +kernel
def t152990 : CertTree := (.dual 10000 [(1667,p 0x1a48841842082102),(1666,p 0x6922106)] [])
theorem t152990_ok : checkTreeNode 11 72 12 [1,6,2,0,0,5,11,4,10,3] [] [] t152990 = true := by
  decide +kernel
def t152989 : CertTree := (.branch false t184956 [(3,t184957),(6,t184958)])
theorem t152989_ok : checkTreeNode 11 72 12 [1,6,2,0,11,5,0,4,10,3] [] [] t152989 = true := by
  dsimp only [t152989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184956_ok,t184957_ok,t184958_ok]
  decide +kernel
def t152988 : CertTree := (.conflictDup 2 4 8 10)
theorem t152988_ok : checkTreeNode 11 72 12 [1,6,2,11,0,5,0,4,10,3] [] [] t152988 = true := by
  decide +kernel
def t152987 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t152987_ok : checkTreeNode 11 72 12 [1,6,2,0,0,5,0,4,10,3] [11] [] t152987 = true := by
  decide +kernel
def t152986 : CertTree := (.conflictDup 6 8 8 10)
theorem t152986_ok : checkTreeNode 11 72 12 [1,6,2,0,0,5,10,4,11,3] [] [] t152986 = true := by
  decide +kernel
def t152985 : CertTree := (.branch false t184953 [(3,t184954),(8,t184955)])
theorem t152985_ok : checkTreeNode 11 72 12 [1,6,2,0,11,5,10,4,0,3] [] [] t152985 = true := by
  dsimp only [t152985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184953_ok,t184954_ok,t184955_ok]
  decide +kernel
def t152984 : CertTree := (.conflictDup 1 4 5 8)
theorem t152984_ok : checkTreeNode 11 72 12 [1,6,2,11,0,5,10,4,0,3] [] [] t152984 = true := by
  decide +kernel
def t152983 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152983_ok : checkTreeNode 11 72 12 [1,6,2,0,0,5,10,4,0,3] [11] [] t152983 = true := by
  decide +kernel
def t152982 : CertTree := (.conflictDup 4 6 7 9)
theorem t152982_ok : checkTreeNode 11 72 12 [1,6,2,0,10,5,0,4,11,3] [] [] t152982 = true := by
  decide +kernel
def t152981 : CertTree := (.conflictDup 4 6 6 8)
theorem t152981_ok : checkTreeNode 11 72 12 [1,6,2,0,10,5,11,4,0,3] [] [] t152981 = true := by
  decide +kernel
def t152980 : CertTree := (.branch false t184950 [(6,t184951),(8,t184952)])
theorem t152980_ok : checkTreeNode 11 72 12 [1,6,2,11,10,5,0,4,0,3] [] [] t152980 = true := by
  dsimp only [t152980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184950_ok,t184951_ok,t184952_ok]
  decide +kernel
def t152979 : CertTree := (.dual 8 [(1,p 0x54a4a0a90730739468a41842082102),(1,p 0x14948739c2108)] [])
theorem t152979_ok : checkTreeNode 11 72 12 [1,6,2,0,10,5,0,4,0,3] [11] [] t152979 = true := by
  decide +kernel
def t152978 : CertTree := (.branch false t184946 [(3,t184947),(6,t184948),(8,t184949)])
theorem t152978_ok : checkTreeNode 11 72 12 [1,7,2,0,5,6,0,4,0,3] [] [] t152978 = true := by
  dsimp only [t152978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184946_ok,t184947_ok,t184948_ok,t184949_ok]
  decide +kernel
def t152977 : CertTree := (.branch false t184943 [(3,t184944),(5,t184945)])
theorem t152977_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,11,4,10,3] [] [] t152977 = true := by
  dsimp only [t152977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184943_ok,t184944_ok,t184945_ok]
  decide +kernel
def t152976 : CertTree := (.branch false t184940 [(3,t184941),(6,t184942)])
theorem t152976_ok : checkTreeNode 11 72 12 [1,6,2,0,5,11,0,4,10,3] [] [] t152976 = true := by
  dsimp only [t152976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184940_ok,t184941_ok,t184942_ok]
  decide +kernel
def t152975 : CertTree := (.conflictDup 2 4 8 10)
theorem t152975_ok : checkTreeNode 11 72 12 [1,6,2,11,5,0,0,4,10,3] [] [] t152975 = true := by
  decide +kernel
def t152974 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t152974_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,0,4,10,3] [11] [] t152974 = true := by
  decide +kernel
def t152973 : CertTree := (.conflictDup 6 8 8 10)
theorem t152973_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,10,4,11,3] [] [] t152973 = true := by
  decide +kernel
def t152972 : CertTree := (.branch false t184937 [(3,t184938),(8,t184939)])
theorem t152972_ok : checkTreeNode 11 72 12 [1,6,2,0,5,11,10,4,0,3] [] [] t152972 = true := by
  dsimp only [t152972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184937_ok,t184938_ok,t184939_ok]
  decide +kernel
def t152971 : CertTree := (.dual 4 [(1,p 0x15292822318a)] [])
theorem t152971_ok : checkTreeNode 11 72 12 [1,6,2,11,5,0,10,4,0,3] [] [] t152971 = true := by
  decide +kernel
def t152970 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152970_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,10,4,0,3] [11] [] t152970 = true := by
  decide +kernel
def t152969 : CertTree := (.conflictDup 4 6 7 9)
theorem t152969_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,0,4,11,3] [] [] t152969 = true := by
  decide +kernel
def t152968 : CertTree := (.conflictDup 4 6 6 8)
theorem t152968_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,11,4,0,3] [] [] t152968 = true := by
  decide +kernel
def t152967 : CertTree := (.dual 10000 [(769,p 0x2a525044839839ca),(1346,p 0x1529282241cc),(385,p 0x1529281e39cc)] [])
theorem t152967_ok : checkTreeNode 11 72 12 [1,6,2,11,5,10,0,4,0,3] [] [] t152967 = true := by
  decide +kernel
def t152966 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152966_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,0,4,0,3] [11] [] t152966 = true := by
  decide +kernel
def t114928 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t114928_ok : checkTreeNode 11 72 11 [1,0,2,0,7,6,10,4,5,3] [] [] t114928 = true := by
  decide +kernel
def t114927 : CertTree := (.conflictDup 2 4 7 10)
theorem t114927_ok : checkTreeNode 11 72 11 [1,0,2,10,7,6,0,4,5,3] [] [] t114927 = true := by
  decide +kernel
def t114926 : CertTree := (.conflictDup 1 3 7 10)
theorem t114926_ok : checkTreeNode 11 72 11 [1,10,2,0,7,6,0,4,5,3] [] [] t114926 = true := by
  decide +kernel
def t114925 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t114925_ok : checkTreeNode 11 72 11 [1,0,2,0,7,6,0,4,5,3] [10] [] t114925 = true := by
  decide +kernel
def t114924 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t114924_ok : checkTreeNode 11 72 11 [1,0,2,0,6,7,10,4,5,3] [] [] t114924 = true := by
  decide +kernel
def t114923 : CertTree := (.conflictDup 2 4 7 10)
theorem t114923_ok : checkTreeNode 11 72 11 [1,0,2,10,6,7,0,4,5,3] [] [] t114923 = true := by
  decide +kernel
def t114922 : CertTree := (.conflictDup 1 3 7 10)
theorem t114922_ok : checkTreeNode 11 72 11 [1,10,2,0,6,7,0,4,5,3] [] [] t114922 = true := by
  decide +kernel
def t114921 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t114921_ok : checkTreeNode 11 72 11 [1,0,2,0,6,7,0,4,5,3] [10] [] t114921 = true := by
  decide +kernel
def t114920 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114920_ok : checkTreeNode 11 72 11 [1,0,2,6,0,7,5,4,10,3] [] [] t114920 = true := by
  decide +kernel
def t114919 : CertTree := (.conflictDup 3 5 5 8)
theorem t114919_ok : checkTreeNode 11 72 11 [1,0,2,6,10,7,5,4,0,3] [] [] t114919 = true := by
  decide +kernel
def t114918 : CertTree := (.conflictDup 1 3 5 7)
theorem t114918_ok : checkTreeNode 11 72 11 [1,10,2,6,0,7,5,4,0,3] [] [] t114918 = true := by
  decide +kernel
def t114917 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t114917_ok : checkTreeNode 11 72 11 [1,0,2,6,0,7,5,4,0,3] [10] [] t114917 = true := by
  decide +kernel
def t114916 : CertTree := (.conflictDup 3 5 8 10)
theorem t114916_ok : checkTreeNode 11 72 11 [1,0,2,6,7,0,5,4,10,3] [] [] t114916 = true := by
  decide +kernel
def t114915 : CertTree := (.conflictDup 2 5 5 7)
theorem t114915_ok : checkTreeNode 11 72 11 [1,0,2,6,7,10,5,4,0,3] [] [] t114915 = true := by
  decide +kernel
def t114914 : CertTree := (.conflictDup 0 3 3 5)
theorem t114914_ok : checkTreeNode 11 72 11 [1,10,2,6,7,0,5,4,0,3] [] [] t114914 = true := by
  decide +kernel
def t114913 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t114913_ok : checkTreeNode 11 72 11 [1,0,2,6,7,0,5,4,0,3] [10] [] t114913 = true := by
  decide +kernel
def t114912 : CertTree := (.advance 4 6 t152991)
theorem t114912_ok : checkTreeNode 11 72 11 [1,7,2,0,6,5,0,4,0,3] [] [] t114912 = true := by
  dsimp only [t114912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152991_ok]
  decide +kernel
def t114911 : CertTree := (.branch false t152987 [(3,t152988),(4,t152989),(6,t152990)])
theorem t114911_ok : checkTreeNode 11 72 11 [1,6,2,0,0,5,0,4,10,3] [] [] t114911 = true := by
  dsimp only [t114911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152987_ok,t152988_ok,t152989_ok,t152990_ok]
  decide +kernel
def t114910 : CertTree := (.branch false t152983 [(3,t152984),(4,t152985),(8,t152986)])
theorem t114910_ok : checkTreeNode 11 72 11 [1,6,2,0,0,5,10,4,0,3] [] [] t114910 = true := by
  dsimp only [t114910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152983_ok,t152984_ok,t152985_ok,t152986_ok]
  decide +kernel
def t114909 : CertTree := (.branch false t152979 [(3,t152980),(6,t152981),(8,t152982)])
theorem t114909_ok : checkTreeNode 11 72 11 [1,6,2,0,10,5,0,4,0,3] [] [] t114909 = true := by
  dsimp only [t114909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152979_ok,t152980_ok,t152981_ok,t152982_ok]
  decide +kernel
def t114908 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t114908_ok : checkTreeNode 11 72 11 [1,6,2,10,0,5,0,4,0,3] [] [] t114908 = true := by
  decide +kernel
def t114907 : CertTree := (.dual 10002 [(395,p 0xa94941528e62268a41852082102),(789,p 0xa94941520e61a58a41852082102),(132,p 0x54a4a0890730d24420c2104),(263,p 0x15292810738d24420c2104),(132,p 0x2a525020e71a2108),(1842,p 0x294a)] [])
theorem t114907_ok : checkTreeNode 11 72 11 [1,6,2,0,0,5,0,4,0,3] [10] [] t114907 = true := by
  decide +kernel
def t114906 : CertTree := (.advance 4 6 t152978)
theorem t114906_ok : checkTreeNode 11 72 11 [1,7,2,0,5,6,0,4,0,3] [] [] t114906 = true := by
  dsimp only [t114906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152978_ok]
  decide +kernel
def t114905 : CertTree := (.branch false t152974 [(3,t152975),(5,t152976),(6,t152977)])
theorem t114905_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,0,4,10,3] [] [] t114905 = true := by
  dsimp only [t114905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152974_ok,t152975_ok,t152976_ok,t152977_ok]
  decide +kernel
def t114904 : CertTree := (.branch false t152970 [(3,t152971),(5,t152972),(8,t152973)])
theorem t114904_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,10,4,0,3] [] [] t114904 = true := by
  dsimp only [t114904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152970_ok,t152971_ok,t152972_ok,t152973_ok]
  decide +kernel
def t114903 : CertTree := (.branch false t152966 [(3,t152967),(6,t152968),(8,t152969)])
theorem t114903_ok : checkTreeNode 11 72 11 [1,6,2,0,5,10,0,4,0,3] [] [] t114903 = true := by
  dsimp only [t114903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152966_ok,t152967_ok,t152968_ok,t152969_ok]
  decide +kernel
def t114902 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t114902_ok : checkTreeNode 11 72 11 [1,6,2,10,5,0,0,4,0,3] [] [] t114902 = true := by
  decide +kernel
def t114901 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t114901_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,0,4,0,3] [10] [] t114901 = true := by
  decide +kernel
def t76215 : CertTree := (.branch false t114925 [(1,t114926),(3,t114927),(6,t114928)])
theorem t76215_ok : checkTreeNode 11 72 10 [1,0,2,0,7,6,0,4,5,3] [] [] t76215 = true := by
  dsimp only [t76215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114925_ok,t114926_ok,t114927_ok,t114928_ok]
  decide +kernel
def t76214 : CertTree := (.branch false t114921 [(1,t114922),(3,t114923),(6,t114924)])
theorem t76214_ok : checkTreeNode 11 72 10 [1,0,2,0,6,7,0,4,5,3] [] [] t76214 = true := by
  dsimp only [t76214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114921_ok,t114922_ok,t114923_ok,t114924_ok]
  decide +kernel
def t76213 : CertTree := (.branch false t114917 [(1,t114918),(4,t114919),(8,t114920)])
theorem t76213_ok : checkTreeNode 11 72 10 [1,0,2,6,0,7,5,4,0,3] [] [] t76213 = true := by
  dsimp only [t76213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114917_ok,t114918_ok,t114919_ok,t114920_ok]
  decide +kernel
def t76212 : CertTree := (.branch false t114913 [(1,t114914),(5,t114915),(8,t114916)])
theorem t76212_ok : checkTreeNode 11 72 10 [1,0,2,6,7,0,5,4,0,3] [] [] t76212 = true := by
  dsimp only [t76212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114913_ok,t114914_ok,t114915_ok,t114916_ok]
  decide +kernel
def t76211 : CertTree := (.advance 0 3 t114912)
theorem t76211_ok : checkTreeNode 11 72 10 [1,7,2,0,6,5,0,4,0,3] [] [] t76211 = true := by
  dsimp only [t76211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114912_ok]
  decide +kernel
def t76210 : CertTree := (.conflictDup 5 7 7 10)
theorem t76210_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,9,4,7,3] [] [] t76210 = true := by
  decide +kernel
def t76209 : CertTree := (.conflictDup 4 6 7 10)
theorem t76209_ok : checkTreeNode 11 72 10 [1,0,2,6,9,5,0,4,7,3] [] [] t76209 = true := by
  decide +kernel
def t76208 : CertTree := (.conflictDup 0 2 8 10)
theorem t76208_ok : checkTreeNode 11 72 10 [1,9,2,6,0,5,0,4,7,3] [] [] t76208 = true := by
  decide +kernel
def t76207 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76207_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,0,4,7,3] [9] [] t76207 = true := by
  decide +kernel
def t76206 : CertTree := (.conflictDup 5 7 8 10)
theorem t76206_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,7,4,9,3] [] [] t76206 = true := by
  decide +kernel
def t76205 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t76205_ok : checkTreeNode 11 72 10 [1,0,2,6,9,5,7,4,0,3] [] [] t76205 = true := by
  decide +kernel
def t76204 : CertTree := (.conflictDup 1 3 6 8)
theorem t76204_ok : checkTreeNode 11 72 10 [1,9,2,6,0,5,7,4,0,3] [] [] t76204 = true := by
  decide +kernel
def t76203 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76203_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,7,4,0,3] [9] [] t76203 = true := by
  decide +kernel
def t76202 : CertTree := (.branch false t114907 [(3,t114908),(4,t114909),(6,t114910),(8,t114911)])
theorem t76202_ok : checkTreeNode 11 72 10 [1,6,2,0,0,5,0,4,0,3] [] [] t76202 = true := by
  dsimp only [t76202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114907_ok,t114908_ok,t114909_ok,t114910_ok,t114911_ok]
  decide +kernel
def t76201 : CertTree := (.advance 0 3 t114906)
theorem t76201_ok : checkTreeNode 11 72 10 [1,7,2,0,5,6,0,4,0,3] [] [] t76201 = true := by
  dsimp only [t76201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114906_ok]
  decide +kernel
def t76200 : CertTree := (.branch false t114901 [(3,t114902),(5,t114903),(6,t114904),(8,t114905)])
theorem t76200_ok : checkTreeNode 11 72 10 [1,6,2,0,5,0,0,4,0,3] [] [] t76200 = true := by
  dsimp only [t76200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114901_ok,t114902_ok,t114903_ok,t114904_ok,t114905_ok]
  decide +kernel
def t43294 : CertTree := (.advance 7 9 t76215)
theorem t43294_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,0,4,5,3] [] [] t43294 = true := by
  dsimp only [t43294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76215_ok]
  decide +kernel
def t43293 : CertTree := (.advance 7 9 t76214)
theorem t43293_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,0,4,5,3] [] [] t43293 = true := by
  dsimp only [t43293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76214_ok]
  decide +kernel
def t43292 : CertTree := (.conflictDup 5 7 8 10)
theorem t43292_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,5,4,8,3] [] [] t43292 = true := by
  decide +kernel
def t43291 : CertTree := (.conflictDup 3 5 5 8)
theorem t43291_ok : checkTreeNode 11 72 9 [1,0,2,8,7,6,5,4,0,3] [] [] t43291 = true := by
  decide +kernel
def t43290 : CertTree := (.conflictDup 0 2 6 8)
theorem t43290_ok : checkTreeNode 11 72 9 [1,8,2,0,7,6,5,4,0,3] [] [] t43290 = true := by
  decide +kernel
def t43289 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43289_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,5,4,0,3] [8] [] t43289 = true := by
  decide +kernel
def t43288 : CertTree := (.conflictDup 5 7 7 9)
theorem t43288_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,5,4,8,3] [] [] t43288 = true := by
  decide +kernel
def t43287 : CertTree := (.conflictDup 2 5 5 8)
theorem t43287_ok : checkTreeNode 11 72 9 [1,0,2,8,6,7,5,4,0,3] [] [] t43287 = true := by
  decide +kernel
def t43286 : CertTree := (.conflictDup 0 2 6 8)
theorem t43286_ok : checkTreeNode 11 72 9 [1,8,2,0,6,7,5,4,0,3] [] [] t43286 = true := by
  decide +kernel
def t43285 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43285_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,5,4,0,3] [8] [] t43285 = true := by
  decide +kernel
def t43284 : CertTree := (.advance 6 8 t76213)
theorem t43284_ok : checkTreeNode 11 72 9 [1,0,2,6,0,7,5,4,0,3] [] [] t43284 = true := by
  dsimp only [t43284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76213_ok]
  decide +kernel
def t43283 : CertTree := (.advance 6 8 t76212)
theorem t43283_ok : checkTreeNode 11 72 9 [1,0,2,6,7,0,5,4,0,3] [] [] t43283 = true := by
  dsimp only [t43283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76212_ok]
  decide +kernel
def t43282 : CertTree := (.conflictDup 5 7 7 10)
theorem t43282_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,8,4,6,3] [] [] t43282 = true := by
  decide +kernel
def t43281 : CertTree := (.conflictDup 2 4 7 9)
theorem t43281_ok : checkTreeNode 11 72 9 [1,0,2,8,7,5,0,4,6,3] [] [] t43281 = true := by
  decide +kernel
def t43280 : CertTree := (.conflictDup 0 2 8 10)
theorem t43280_ok : checkTreeNode 11 72 9 [1,8,2,0,7,5,0,4,6,3] [] [] t43280 = true := by
  decide +kernel
def t43279 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t43279_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,0,4,6,3] [8] [] t43279 = true := by
  decide +kernel
def t43278 : CertTree := (.conflictDup 5 7 8 10)
theorem t43278_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,6,4,8,3] [] [] t43278 = true := by
  decide +kernel
def t43277 : CertTree := (.conflictDup 2 4 6 8)
theorem t43277_ok : checkTreeNode 11 72 9 [1,0,2,8,7,5,6,4,0,3] [] [] t43277 = true := by
  decide +kernel
def t43276 : CertTree := (.conflictDup 1 3 6 8)
theorem t43276_ok : checkTreeNode 11 72 9 [1,8,2,0,7,5,6,4,0,3] [] [] t43276 = true := by
  decide +kernel
def t43275 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43275_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,6,4,0,3] [8] [] t43275 = true := by
  decide +kernel
def t43274 : CertTree := (.conflictDup 5 7 8 10)
theorem t43274_ok : checkTreeNode 11 72 9 [1,0,2,7,0,5,6,4,8,3] [] [] t43274 = true := by
  decide +kernel
def t43273 : CertTree := (.conflictDup 3 5 5 8)
theorem t43273_ok : checkTreeNode 11 72 9 [1,0,2,7,8,5,6,4,0,3] [] [] t43273 = true := by
  decide +kernel
def t43272 : CertTree := (.conflictDup 1 3 6 8)
theorem t43272_ok : checkTreeNode 11 72 9 [1,8,2,7,0,5,6,4,0,3] [] [] t43272 = true := by
  decide +kernel
def t43271 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43271_ok : checkTreeNode 11 72 9 [1,0,2,7,0,5,6,4,0,3] [8] [] t43271 = true := by
  decide +kernel
def t43270 : CertTree := (.advance 1 3 t76211)
theorem t43270_ok : checkTreeNode 11 72 9 [1,7,2,0,6,5,0,4,0,3] [] [] t43270 = true := by
  dsimp only [t43270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76211_ok]
  decide +kernel
def t43269 : CertTree := (.branch false t76207 [(1,t76208),(4,t76209),(6,t76210)])
theorem t43269_ok : checkTreeNode 11 72 9 [1,0,2,6,0,5,0,4,7,3] [] [] t43269 = true := by
  dsimp only [t43269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76207_ok,t76208_ok,t76209_ok,t76210_ok]
  decide +kernel
def t43268 : CertTree := (.branch false t76203 [(1,t76204),(4,t76205),(8,t76206)])
theorem t43268_ok : checkTreeNode 11 72 9 [1,0,2,6,0,5,7,4,0,3] [] [] t43268 = true := by
  dsimp only [t43268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76203_ok,t76204_ok,t76205_ok,t76206_ok]
  decide +kernel
def t43267 : CertTree := (.advance 0 3 t76202)
theorem t43267_ok : checkTreeNode 11 72 9 [1,6,2,0,0,5,0,4,0,3] [] [] t43267 = true := by
  dsimp only [t43267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76202_ok]
  decide +kernel
def t43266 : CertTree := (.conflictDup 4 6 6 8)
theorem t43266_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,8,4,6,3] [] [] t43266 = true := by
  decide +kernel
def t43265 : CertTree := (.conflictDup 3 5 7 10)
theorem t43265_ok : checkTreeNode 11 72 9 [1,0,2,8,5,7,0,4,6,3] [] [] t43265 = true := by
  decide +kernel
def t43264 : CertTree := (.conflictDup 0 2 8 10)
theorem t43264_ok : checkTreeNode 11 72 9 [1,8,2,0,5,7,0,4,6,3] [] [] t43264 = true := by
  decide +kernel
def t43263 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t43263_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,0,4,6,3] [8] [] t43263 = true := by
  decide +kernel
def t43262 : CertTree := (.conflictDup 4 6 7 9)
theorem t43262_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,6,4,8,3] [] [] t43262 = true := by
  decide +kernel
def t43261 : CertTree := (.conflictDup 2 4 6 8)
theorem t43261_ok : checkTreeNode 11 72 9 [1,0,2,8,5,7,6,4,0,3] [] [] t43261 = true := by
  decide +kernel
def t43260 : CertTree := (.conflictDup 1 3 6 8)
theorem t43260_ok : checkTreeNode 11 72 9 [1,8,2,0,5,7,6,4,0,3] [] [] t43260 = true := by
  decide +kernel
def t43259 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43259_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,6,4,0,3] [8] [] t43259 = true := by
  decide +kernel
def t43258 : CertTree := (.conflictDup 3 5 7 9)
theorem t43258_ok : checkTreeNode 11 72 9 [1,0,2,7,5,0,6,4,8,3] [] [] t43258 = true := by
  decide +kernel
def t43257 : CertTree := (.conflictDup 2 5 5 7)
theorem t43257_ok : checkTreeNode 11 72 9 [1,0,2,7,5,8,6,4,0,3] [] [] t43257 = true := by
  decide +kernel
def t43256 : CertTree := (.conflictDup 1 3 6 8)
theorem t43256_ok : checkTreeNode 11 72 9 [1,8,2,7,5,0,6,4,0,3] [] [] t43256 = true := by
  decide +kernel
def t43255 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t43255_ok : checkTreeNode 11 72 9 [1,0,2,7,5,0,6,4,0,3] [8] [] t43255 = true := by
  decide +kernel
def t43254 : CertTree := (.advance 1 3 t76201)
theorem t43254_ok : checkTreeNode 11 72 9 [1,7,2,0,5,6,0,4,0,3] [] [] t43254 = true := by
  dsimp only [t43254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76201_ok]
  decide +kernel
def t43253 : CertTree := (.advance 0 3 t76200)
theorem t43253_ok : checkTreeNode 11 72 9 [1,6,2,0,5,0,0,4,0,3] [] [] t43253 = true := by
  dsimp only [t43253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76200_ok]
  decide +kernel
def t21138 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t21138_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,7,4,5,3] [] [] t21138 = true := by
  decide +kernel
def t21137 : CertTree := (.advance 8 10 t43294)
theorem t21137_ok : checkTreeNode 11 72 8 [1,0,2,0,7,6,0,4,5,3] [] [] t21137 = true := by
  dsimp only [t21137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43294_ok]
  decide +kernel
def t21136 : CertTree := (.conflictDup 2 4 7 9)
theorem t21136_ok : checkTreeNode 11 72 8 [1,0,2,7,0,6,0,4,5,3] [] [] t21136 = true := by
  decide +kernel
def t21135 : CertTree := (.conflictDup 0 2 8 10)
theorem t21135_ok : checkTreeNode 11 72 8 [1,7,2,0,0,6,0,4,5,3] [] [] t21135 = true := by
  decide +kernel
def t21134 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t21134_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,0,4,5,3] [7] [] t21134 = true := by
  decide +kernel
def t21133 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t21133_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,7,4,5,3] [] [] t21133 = true := by
  decide +kernel
def t21132 : CertTree := (.advance 8 10 t43293)
theorem t21132_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,0,4,5,3] [] [] t21132 = true := by
  dsimp only [t21132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43293_ok]
  decide +kernel
def t21131 : CertTree := (.conflictDup 2 4 7 9)
theorem t21131_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,0,4,5,3] [] [] t21131 = true := by
  decide +kernel
def t21130 : CertTree := (.conflictDup 0 2 8 10)
theorem t21130_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,0,4,5,3] [] [] t21130 = true := by
  decide +kernel
def t21129 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21129_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,0,4,5,3] [7] [] t21129 = true := by
  decide +kernel
def t21128 : CertTree := (.conflictDup 5 7 7 9)
theorem t21128_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,5,4,7,3] [] [] t21128 = true := by
  decide +kernel
def t21127 : CertTree := (.branch false t43289 [(1,t43290),(3,t43291),(8,t43292)])
theorem t21127_ok : checkTreeNode 11 72 8 [1,0,2,0,7,6,5,4,0,3] [] [] t21127 = true := by
  dsimp only [t21127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43289_ok,t43290_ok,t43291_ok,t43292_ok]
  decide +kernel
def t21126 : CertTree := (.conflictDup 2 4 6 8)
theorem t21126_ok : checkTreeNode 11 72 8 [1,0,2,7,0,6,5,4,0,3] [] [] t21126 = true := by
  decide +kernel
def t21125 : CertTree := (.conflictDup 1 3 6 8)
theorem t21125_ok : checkTreeNode 11 72 8 [1,7,2,0,0,6,5,4,0,3] [] [] t21125 = true := by
  decide +kernel
def t21124 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t21124_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,5,4,0,3] [7] [] t21124 = true := by
  decide +kernel
def t21123 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t21123_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,5,4,7,3] [] [] t21123 = true := by
  decide +kernel
def t21122 : CertTree := (.branch false t43285 [(1,t43286),(3,t43287),(8,t43288)])
theorem t21122_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,5,4,0,3] [] [] t21122 = true := by
  dsimp only [t21122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43285_ok,t43286_ok,t43287_ok,t43288_ok]
  decide +kernel
def t21121 : CertTree := (.conflictDup 2 4 6 8)
theorem t21121_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,5,4,0,3] [] [] t21121 = true := by
  decide +kernel
def t21120 : CertTree := (.conflictDup 1 3 6 8)
theorem t21120_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,5,4,0,3] [] [] t21120 = true := by
  decide +kernel
def t21119 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t21119_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,5,4,0,3] [7] [] t21119 = true := by
  decide +kernel
def t21118 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t21118_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,5,4,7,3] [] [] t21118 = true := by
  decide +kernel
def t21117 : CertTree := (.advance 2 4 t43284)
theorem t21117_ok : checkTreeNode 11 72 8 [1,0,2,6,0,7,5,4,0,3] [] [] t21117 = true := by
  dsimp only [t21117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43284_ok]
  decide +kernel
def t21116 : CertTree := (.advance 2 4 t43283)
theorem t21116_ok : checkTreeNode 11 72 8 [1,0,2,6,7,0,5,4,0,3] [] [] t21116 = true := by
  dsimp only [t21116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43283_ok]
  decide +kernel
def t21115 : CertTree := (.conflictDup 1 3 6 8)
theorem t21115_ok : checkTreeNode 11 72 8 [1,7,2,6,0,0,5,4,0,3] [] [] t21115 = true := by
  decide +kernel
def t21114 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t21114_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,5,4,0,3] [7] [] t21114 = true := by
  decide +kernel
def t21113 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t21113_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,7,4,6,3] [] [] t21113 = true := by
  decide +kernel
def t21112 : CertTree := (.branch false t43279 [(1,t43280),(3,t43281),(6,t43282)])
theorem t21112_ok : checkTreeNode 11 72 8 [1,0,2,0,7,5,0,4,6,3] [] [] t21112 = true := by
  dsimp only [t21112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43279_ok,t43280_ok,t43281_ok,t43282_ok]
  decide +kernel
def t21111 : CertTree := (.conflictDup 2 4 8 10)
theorem t21111_ok : checkTreeNode 11 72 8 [1,0,2,7,0,5,0,4,6,3] [] [] t21111 = true := by
  decide +kernel
def t21110 : CertTree := (.conflictDup 1 3 8 10)
theorem t21110_ok : checkTreeNode 11 72 8 [1,7,2,0,0,5,0,4,6,3] [] [] t21110 = true := by
  decide +kernel
def t21109 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t21109_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,0,4,6,3] [7] [] t21109 = true := by
  decide +kernel
def t21108 : CertTree := (.conflictDup 6 8 8 10)
theorem t21108_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,6,4,7,3] [] [] t21108 = true := by
  decide +kernel
def t21107 : CertTree := (.branch false t43275 [(1,t43276),(3,t43277),(8,t43278)])
theorem t21107_ok : checkTreeNode 11 72 8 [1,0,2,0,7,5,6,4,0,3] [] [] t21107 = true := by
  dsimp only [t21107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43275_ok,t43276_ok,t43277_ok,t43278_ok]
  decide +kernel
def t21106 : CertTree := (.branch false t43271 [(1,t43272),(4,t43273),(8,t43274)])
theorem t21106_ok : checkTreeNode 11 72 8 [1,0,2,7,0,5,6,4,0,3] [] [] t21106 = true := by
  dsimp only [t21106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43271_ok,t43272_ok,t43273_ok,t43274_ok]
  decide +kernel
def t21105 : CertTree := (.conflictDup 0 3 6 8)
theorem t21105_ok : checkTreeNode 11 72 8 [1,7,2,0,0,5,6,4,0,3] [] [] t21105 = true := by
  decide +kernel
def t21104 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t21104_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,6,4,0,3] [7] [] t21104 = true := by
  decide +kernel
def t21103 : CertTree := (.conflictDup 4 6 7 9)
theorem t21103_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,4,7,3] [] [] t21103 = true := by
  decide +kernel
def t21102 : CertTree := (.conflictDup 4 6 6 8)
theorem t21102_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,7,4,0,3] [] [] t21102 = true := by
  decide +kernel
def t21101 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21101_ok : checkTreeNode 11 72 8 [1,0,2,7,6,5,0,4,0,3] [] [] t21101 = true := by
  decide +kernel
def t21100 : CertTree := (.advance 0 2 t43270)
theorem t21100_ok : checkTreeNode 11 72 8 [1,7,2,0,6,5,0,4,0,3] [] [] t21100 = true := by
  dsimp only [t21100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43270_ok]
  decide +kernel
def t21099 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t21099_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,4,0,3] [7] [] t21099 = true := by
  decide +kernel
def t21098 : CertTree := (.advance 2 4 t43269)
theorem t21098_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,0,4,7,3] [] [] t21098 = true := by
  dsimp only [t21098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43269_ok]
  decide +kernel
def t21097 : CertTree := (.advance 2 4 t43268)
theorem t21097_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,7,4,0,3] [] [] t21097 = true := by
  dsimp only [t21097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43268_ok]
  decide +kernel
def t21096 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21096_ok : checkTreeNode 11 72 8 [1,0,2,6,7,5,0,4,0,3] [] [] t21096 = true := by
  decide +kernel
def t21095 : CertTree := (.conflictDup 0 2 2 4)
theorem t21095_ok : checkTreeNode 11 72 8 [1,7,2,6,0,5,0,4,0,3] [] [] t21095 = true := by
  decide +kernel
def t21094 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21094_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,0,4,0,3] [7] [] t21094 = true := by
  decide +kernel
def t21093 : CertTree := (.advance 1 3 t43267)
theorem t21093_ok : checkTreeNode 11 72 8 [1,6,2,0,0,5,0,4,0,3] [] [] t21093 = true := by
  dsimp only [t21093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43267_ok]
  decide +kernel
def t21092 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t21092_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,7,4,6,3] [] [] t21092 = true := by
  decide +kernel
def t21091 : CertTree := (.branch false t43263 [(1,t43264),(3,t43265),(6,t43266)])
theorem t21091_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,0,4,6,3] [] [] t21091 = true := by
  dsimp only [t21091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43263_ok,t43264_ok,t43265_ok,t43266_ok]
  decide +kernel
def t21090 : CertTree := (.conflictDup 2 4 8 10)
theorem t21090_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,0,4,6,3] [] [] t21090 = true := by
  decide +kernel
def t21089 : CertTree := (.conflictDup 1 3 8 10)
theorem t21089_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,0,4,6,3] [] [] t21089 = true := by
  decide +kernel
def t21088 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21088_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,0,4,6,3] [7] [] t21088 = true := by
  decide +kernel
def t21087 : CertTree := (.conflictDup 6 8 8 10)
theorem t21087_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,6,4,7,3] [] [] t21087 = true := by
  decide +kernel
def t21086 : CertTree := (.branch false t43259 [(1,t43260),(3,t43261),(8,t43262)])
theorem t21086_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,6,4,0,3] [] [] t21086 = true := by
  dsimp only [t21086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43259_ok,t43260_ok,t43261_ok,t43262_ok]
  decide +kernel
def t21085 : CertTree := (.branch false t43255 [(1,t43256),(5,t43257),(8,t43258)])
theorem t21085_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,6,4,0,3] [] [] t21085 = true := by
  dsimp only [t21085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43255_ok,t43256_ok,t43257_ok,t43258_ok]
  decide +kernel
def t21084 : CertTree := (.conflictDup 0 3 6 8)
theorem t21084_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,6,4,0,3] [] [] t21084 = true := by
  decide +kernel
def t21083 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t21083_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,6,4,0,3] [7] [] t21083 = true := by
  decide +kernel
def t21082 : CertTree := (.conflictDup 4 6 7 9)
theorem t21082_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,4,7,3] [] [] t21082 = true := by
  decide +kernel
def t21081 : CertTree := (.conflictDup 4 6 6 8)
theorem t21081_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,7,4,0,3] [] [] t21081 = true := by
  decide +kernel
def t21080 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21080_ok : checkTreeNode 11 72 8 [1,0,2,7,5,6,0,4,0,3] [] [] t21080 = true := by
  decide +kernel
def t21079 : CertTree := (.advance 0 2 t43254)
theorem t21079_ok : checkTreeNode 11 72 8 [1,7,2,0,5,6,0,4,0,3] [] [] t21079 = true := by
  dsimp only [t21079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43254_ok]
  decide +kernel
def t21078 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t21078_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,4,0,3] [7] [] t21078 = true := by
  decide +kernel
def t21077 : CertTree := (.conflictDup 3 5 7 9)
theorem t21077_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,0,4,7,3] [] [] t21077 = true := by
  decide +kernel
def t21076 : CertTree := (.conflictDup 3 5 6 8)
theorem t21076_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,7,4,0,3] [] [] t21076 = true := by
  decide +kernel
def t21075 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21075_ok : checkTreeNode 11 72 8 [1,0,2,6,5,7,0,4,0,3] [] [] t21075 = true := by
  decide +kernel
def t21074 : CertTree := (.conflictDup 0 2 2 4)
theorem t21074_ok : checkTreeNode 11 72 8 [1,7,2,6,5,0,0,4,0,3] [] [] t21074 = true := by
  decide +kernel
def t21073 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t21073_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,0,4,0,3] [7] [] t21073 = true := by
  decide +kernel
def t21072 : CertTree := (.advance 1 3 t43253)
theorem t21072_ok : checkTreeNode 11 72 8 [1,6,2,0,5,0,0,4,0,3] [] [] t21072 = true := by
  dsimp only [t21072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43253_ok]
  decide +kernel
def t7811 : CertTree := (.dual 10001 [(1667,p 0x113cb14830e1882),(833,p 0xf2cb10830e1882)] [])
theorem t7811_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,6,4,5,3] [] [] t7811 = true := by
  decide +kernel
def t7810 : CertTree := (.branch false t21134 [(1,t21135),(3,t21136),(4,t21137),(6,t21138)])
theorem t7810_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,0,4,5,3] [] [] t7810 = true := by
  dsimp only [t7810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21134_ok,t21135_ok,t21136_ok,t21137_ok,t21138_ok]
  decide +kernel
def t7809 : CertTree := (.branch false t21129 [(1,t21130),(3,t21131),(5,t21132),(6,t21133)])
theorem t7809_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,0,4,5,3] [] [] t7809 = true := by
  dsimp only [t7809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21129_ok,t21130_ok,t21131_ok,t21132_ok,t21133_ok]
  decide +kernel
def t7808 : CertTree := (.conflictDup 2 4 8 10)
theorem t7808_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,0,4,5,3] [] [] t7808 = true := by
  decide +kernel
def t7807 : CertTree := (.conflictDup 1 3 8 10)
theorem t7807_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,0,4,5,3] [] [] t7807 = true := by
  decide +kernel
def t7806 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7806_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,0,4,5,3] [6] [] t7806 = true := by
  decide +kernel
def t7805 : CertTree := (.conflictDup 6 8 8 10)
theorem t7805_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,5,4,6,3] [] [] t7805 = true := by
  decide +kernel
def t7804 : CertTree := (.branch false t21124 [(1,t21125),(3,t21126),(4,t21127),(8,t21128)])
theorem t7804_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,5,4,0,3] [] [] t7804 = true := by
  dsimp only [t7804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21124_ok,t21125_ok,t21126_ok,t21127_ok,t21128_ok]
  decide +kernel
def t7803 : CertTree := (.branch false t21119 [(1,t21120),(3,t21121),(5,t21122),(8,t21123)])
theorem t7803_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,5,4,0,3] [] [] t7803 = true := by
  dsimp only [t7803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21119_ok,t21120_ok,t21121_ok,t21122_ok,t21123_ok]
  decide +kernel
def t7802 : CertTree := (.branch false t21114 [(1,t21115),(4,t21116),(5,t21117),(8,t21118)])
theorem t7802_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,5,4,0,3] [] [] t7802 = true := by
  dsimp only [t7802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21114_ok,t21115_ok,t21116_ok,t21117_ok,t21118_ok]
  decide +kernel
def t7801 : CertTree := (.conflictDup 0 3 6 8)
theorem t7801_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,5,4,0,3] [] [] t7801 = true := by
  decide +kernel
def t7800 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t7800_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,5,4,0,3] [6] [] t7800 = true := by
  decide +kernel
def t7799 : CertTree := (.branch false t21109 [(1,t21110),(3,t21111),(4,t21112),(6,t21113)])
theorem t7799_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,4,6,3] [] [] t7799 = true := by
  dsimp only [t7799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21109_ok,t21110_ok,t21111_ok,t21112_ok,t21113_ok]
  decide +kernel
def t7798 : CertTree := (.branch false t21104 [(1,t21105),(3,t21106),(4,t21107),(8,t21108)])
theorem t7798_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,6,4,0,3] [] [] t7798 = true := by
  dsimp only [t7798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21104_ok,t21105_ok,t21106_ok,t21107_ok,t21108_ok]
  decide +kernel
def t7797 : CertTree := (.branch false t21099 [(1,t21100),(3,t21101),(6,t21102),(8,t21103)])
theorem t7797_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,0,4,0,3] [] [] t7797 = true := by
  dsimp only [t7797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21099_ok,t21100_ok,t21101_ok,t21102_ok,t21103_ok]
  decide +kernel
def t7796 : CertTree := (.branch false t21094 [(1,t21095),(4,t21096),(6,t21097),(8,t21098)])
theorem t7796_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,0,4,0,3] [] [] t7796 = true := by
  dsimp only [t7796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21094_ok,t21095_ok,t21096_ok,t21097_ok,t21098_ok]
  decide +kernel
def t7795 : CertTree := (.advance 0 2 t21093)
theorem t7795_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,0,4,0,3] [] [] t7795 = true := by
  dsimp only [t7795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21093_ok]
  decide +kernel
def t7794 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t7794_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,4,0,3] [6] [] t7794 = true := by
  decide +kernel
def t7793 : CertTree := (.branch false t21088 [(1,t21089),(3,t21090),(5,t21091),(6,t21092)])
theorem t7793_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,4,6,3] [] [] t7793 = true := by
  dsimp only [t7793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21088_ok,t21089_ok,t21090_ok,t21091_ok,t21092_ok]
  decide +kernel
def t7792 : CertTree := (.branch false t21083 [(1,t21084),(3,t21085),(5,t21086),(8,t21087)])
theorem t7792_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,6,4,0,3] [] [] t7792 = true := by
  dsimp only [t7792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21083_ok,t21084_ok,t21085_ok,t21086_ok,t21087_ok]
  decide +kernel
def t7791 : CertTree := (.branch false t21078 [(1,t21079),(3,t21080),(6,t21081),(8,t21082)])
theorem t7791_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,0,4,0,3] [] [] t7791 = true := by
  dsimp only [t7791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21078_ok,t21079_ok,t21080_ok,t21081_ok,t21082_ok]
  decide +kernel
def t7790 : CertTree := (.branch false t21073 [(1,t21074),(5,t21075),(6,t21076),(8,t21077)])
theorem t7790_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,0,4,0,3] [] [] t7790 = true := by
  dsimp only [t7790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21073_ok,t21074_ok,t21075_ok,t21076_ok,t21077_ok]
  decide +kernel
def t7789 : CertTree := (.advance 0 2 t21072)
theorem t7789_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,0,4,0,3] [] [] t7789 = true := by
  dsimp only [t7789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21072_ok]
  decide +kernel
def t7788 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t7788_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,4,0,3] [6] [] t7788 = true := by
  decide +kernel
def t2251 : CertTree := (.conflictDup 2 4 8 10)
theorem t2251_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,0,0,4,3] [] [] t2251 = true := by
  decide +kernel
def t2250 : CertTree := (.conflictDup 1 3 8 10)
theorem t2250_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,0,0,4,3] [] [] t2250 = true := by
  decide +kernel
def t2249 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t2249_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,0,4,3] [5] [] t2249 = true := by
  decide +kernel
def t2248 : CertTree := (.branch false t7806 [(1,t7807),(3,t7808),(4,t7809),(5,t7810),(6,t7811)])
theorem t2248_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,4,5,3] [] [] t2248 = true := by
  dsimp only [t2248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7806_ok,t7807_ok,t7808_ok,t7809_ok,t7810_ok,t7811_ok]
  decide +kernel
def t2247 : CertTree := (.branch false t7800 [(1,t7801),(3,t7802),(4,t7803),(5,t7804),(8,t7805)])
theorem t2247_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,5,4,0,3] [] [] t2247 = true := by
  dsimp only [t2247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7800_ok,t7801_ok,t7802_ok,t7803_ok,t7804_ok,t7805_ok]
  decide +kernel
def t2246 : CertTree := (.branch false t7794 [(1,t7795),(3,t7796),(4,t7797),(6,t7798),(8,t7799)])
theorem t2246_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,0,4,0,3] [] [] t2246 = true := by
  dsimp only [t2246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7794_ok,t7795_ok,t7796_ok,t7797_ok,t7798_ok,t7799_ok]
  decide +kernel
def t2245 : CertTree := (.branch false t7788 [(1,t7789),(3,t7790),(5,t7791),(6,t7792),(8,t7793)])
theorem t2245_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,0,4,0,3] [] [] t2245 = true := by
  dsimp only [t2245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7788_ok,t7789_ok,t7790_ok,t7791_ok,t7792_ok,t7793_ok]
  decide +kernel
end Pure11L72
