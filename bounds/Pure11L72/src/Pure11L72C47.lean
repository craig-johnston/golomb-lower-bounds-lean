import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230553 : CertTree := (.conflictDup 0 5 6 9)
theorem t230553_ok : checkTreeNode 11 72 19 [6,5,9,12,1,3,18,7,8,2] [] [] t230553 = true := by
  decide +kernel
def t230552 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230552_ok : checkTreeNode 11 72 19 [6,5,9,12,1,3,0,7,8,2] [18] [] t230552 = true := by
  decide +kernel
def t230311 : CertTree := (.branch false t230552 [(6,t230553)])
theorem t230311_ok : checkTreeNode 11 72 18 [6,5,9,12,1,3,0,7,8,2] [] [] t230311 = true := by
  dsimp only [t230311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230552_ok,t230553_ok]
  decide +kernel
def t229816 : CertTree := (.advance 7 10 t230311)
theorem t229816_ok : checkTreeNode 11 72 17 [6,5,9,12,1,3,0,7,8,2] [] [] t229816 = true := by
  dsimp only [t229816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230311_ok]
  decide +kernel
def t229815 : CertTree := (.conflictDup 3 5 7 9)
theorem t229815_ok : checkTreeNode 11 72 17 [5,7,6,16,1,3,11,9,8,2] [] [] t229815 = true := by
  decide +kernel
def t229814 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229814_ok : checkTreeNode 11 72 17 [5,7,6,0,1,3,11,9,8,2] [16] [] t229814 = true := by
  decide +kernel
def t228434 : CertTree := (.advance 3 6 t229816)
theorem t228434_ok : checkTreeNode 11 72 16 [6,5,9,12,1,3,0,7,8,2] [] [] t228434 = true := by
  dsimp only [t228434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229816_ok]
  decide +kernel
def t228433 : CertTree := (.branch false t229814 [(3,t229815)])
theorem t228433_ok : checkTreeNode 11 72 16 [5,7,6,0,1,3,11,9,8,2] [] [] t228433 = true := by
  dsimp only [t228433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229814_ok,t229815_ok]
  decide +kernel
def t225738 : CertTree := (.advance 7 9 t228434)
theorem t225738_ok : checkTreeNode 11 72 15 [6,5,9,12,1,3,0,7,8,2] [] [] t225738 = true := by
  dsimp only [t225738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228434_ok]
  decide +kernel
def t225737 : CertTree := (.advance 4 7 t228433)
theorem t225737_ok : checkTreeNode 11 72 15 [5,7,6,0,1,3,11,9,8,2] [] [] t225737 = true := by
  dsimp only [t225737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228433_ok]
  decide +kernel
def t225736 : CertTree := (.conflictDup 1 6 6 10)
theorem t225736_ok : checkTreeNode 11 72 15 [5,6,7,14,1,3,12,9,8,2] [] [] t225736 = true := by
  decide +kernel
def t225735 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225735_ok : checkTreeNode 11 72 15 [5,6,7,0,1,3,12,9,8,2] [14] [] t225735 = true := by
  decide +kernel
def t220161 : CertTree := (.advance 1 3 t225738)
theorem t220161_ok : checkTreeNode 11 72 14 [6,5,9,12,1,3,0,7,8,2] [] [] t220161 = true := by
  dsimp only [t220161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225738_ok]
  decide +kernel
def t220160 : CertTree := (.conflictDup 4 7 7 9)
theorem t220160_ok : checkTreeNode 11 72 14 [6,5,7,0,1,3,13,9,8,2] [] [] t220160 = true := by
  decide +kernel
def t220159 : CertTree := (.conflictDup 3 6 7 9)
theorem t220159_ok : checkTreeNode 11 72 14 [6,5,7,13,1,3,0,9,8,2] [] [] t220159 = true := by
  decide +kernel
def t220158 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t220158_ok : checkTreeNode 11 72 14 [6,5,7,0,1,3,0,9,8,2] [13] [] t220158 = true := by
  decide +kernel
def t220157 : CertTree := (.advance 5 7 t225737)
theorem t220157_ok : checkTreeNode 11 72 14 [5,7,6,0,1,3,11,9,8,2] [] [] t220157 = true := by
  dsimp only [t220157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225737_ok]
  decide +kernel
def t220156 : CertTree := (.branch false t225735 [(3,t225736)])
theorem t220156_ok : checkTreeNode 11 72 14 [5,6,7,0,1,3,12,9,8,2] [] [] t220156 = true := by
  dsimp only [t220156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225735_ok,t225736_ok]
  decide +kernel
def t207353 : CertTree := (.conflictDup 5 7 7 9)
theorem t207353_ok : checkTreeNode 11 72 13 [6,5,9,0,1,3,12,7,8,2] [] [] t207353 = true := by
  decide +kernel
def t207352 : CertTree := (.advance 3 5 t220161)
theorem t207352_ok : checkTreeNode 11 72 13 [6,5,9,12,1,3,0,7,8,2] [] [] t207352 = true := by
  dsimp only [t207352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220161_ok]
  decide +kernel
def t207351 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207351_ok : checkTreeNode 11 72 13 [6,5,9,0,1,3,0,7,8,2] [12] [] t207351 = true := by
  decide +kernel
def t207350 : CertTree := (.branch false t220158 [(3,t220159),(6,t220160)])
theorem t207350_ok : checkTreeNode 11 72 13 [6,5,7,0,1,3,0,9,8,2] [] [] t207350 = true := by
  dsimp only [t207350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220158_ok,t220159_ok,t220160_ok]
  decide +kernel
def t207349 : CertTree := (.advance 1 3 t220157)
theorem t207349_ok : checkTreeNode 11 72 13 [5,7,6,0,1,3,11,9,8,2] [] [] t207349 = true := by
  dsimp only [t207349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220157_ok]
  decide +kernel
def t207348 : CertTree := (.conflictDup 5 7 7 9)
theorem t207348_ok : checkTreeNode 11 72 13 [5,6,10,0,1,3,12,8,7,2] [] [] t207348 = true := by
  decide +kernel
def t207347 : CertTree := (.conflictDup 1 3 3 6)
theorem t207347_ok : checkTreeNode 11 72 13 [5,6,10,12,1,3,0,8,7,2] [] [] t207347 = true := by
  decide +kernel
def t207346 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207346_ok : checkTreeNode 11 72 13 [5,6,10,0,1,3,0,8,7,2] [12] [] t207346 = true := by
  decide +kernel
def t207345 : CertTree := (.advance 1 3 t220156)
theorem t207345_ok : checkTreeNode 11 72 13 [5,6,7,0,1,3,12,9,8,2] [] [] t207345 = true := by
  dsimp only [t207345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220156_ok]
  decide +kernel
def t207344 : CertTree := (.conflictDup 2 4 7 10)
theorem t207344_ok : checkTreeNode 11 72 13 [5,6,7,12,1,3,0,9,8,2] [] [] t207344 = true := by
  decide +kernel
def t207343 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207343_ok : checkTreeNode 11 72 13 [5,6,7,0,1,3,0,9,8,2] [12] [] t207343 = true := by
  decide +kernel
def t182905 : CertTree := (.branch false t207351 [(3,t207352),(6,t207353)])
theorem t182905_ok : checkTreeNode 11 72 12 [6,5,9,0,1,3,0,7,8,2] [] [] t182905 = true := by
  dsimp only [t182905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207351_ok,t207352_ok,t207353_ok]
  decide +kernel
def t182904 : CertTree := (.advance 1 3 t207350)
theorem t182904_ok : checkTreeNode 11 72 12 [6,5,7,0,1,3,0,9,8,2] [] [] t182904 = true := by
  dsimp only [t182904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207350_ok]
  decide +kernel
def t182903 : CertTree := (.conflictDup 0 3 6 8)
theorem t182903_ok : checkTreeNode 11 72 12 [5,7,9,0,1,3,10,11,6,2] [] [] t182903 = true := by
  decide +kernel
def t182902 : CertTree := (.conflictDup 0 2 3 5)
theorem t182902_ok : checkTreeNode 11 72 12 [5,7,9,11,1,3,10,0,6,2] [] [] t182902 = true := by
  decide +kernel
def t182901 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182901_ok : checkTreeNode 11 72 12 [5,7,9,0,1,3,10,0,6,2] [11] [] t182901 = true := by
  decide +kernel
def t182900 : CertTree := (.advance 0 2 t207349)
theorem t182900_ok : checkTreeNode 11 72 12 [5,7,6,0,1,3,11,9,8,2] [] [] t182900 = true := by
  dsimp only [t182900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207349_ok]
  decide +kernel
def t182899 : CertTree := (.conflictDup 2 4 7 9)
theorem t182899_ok : checkTreeNode 11 72 12 [5,7,6,11,1,3,0,9,8,2] [] [] t182899 = true := by
  decide +kernel
def t182898 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t182898_ok : checkTreeNode 11 72 12 [5,7,6,0,1,3,0,9,8,2] [11] [] t182898 = true := by
  decide +kernel
def t182897 : CertTree := (.branch false t207346 [(3,t207347),(6,t207348)])
theorem t182897_ok : checkTreeNode 11 72 12 [5,6,10,0,1,3,0,8,7,2] [] [] t182897 = true := by
  dsimp only [t182897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207346_ok,t207347_ok,t207348_ok]
  decide +kernel
def t182896 : CertTree := (.branch false t207343 [(3,t207344),(6,t207345)])
theorem t182896_ok : checkTreeNode 11 72 12 [5,6,7,0,1,3,0,9,8,2] [] [] t182896 = true := by
  dsimp only [t182896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207343_ok,t207344_ok,t207345_ok]
  decide +kernel
def t149987 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t149987_ok : checkTreeNode 11 72 11 [6,5,0,0,1,3,10,8,7,2] [] [] t149987 = true := by
  decide +kernel
def t149986 : CertTree := (.conflictDup 0 2 3 5)
theorem t149986_ok : checkTreeNode 11 72 11 [6,5,0,10,1,3,0,8,7,2] [] [] t149986 = true := by
  decide +kernel
def t149985 : CertTree := (.conflictDup 1 3 7 9)
theorem t149985_ok : checkTreeNode 11 72 11 [6,5,10,0,1,3,0,8,7,2] [] [] t149985 = true := by
  decide +kernel
def t149984 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149984_ok : checkTreeNode 11 72 11 [6,5,0,0,1,3,0,8,7,2] [10] [] t149984 = true := by
  decide +kernel
def t149983 : CertTree := (.conflictDup 0 3 7 10)
theorem t149983_ok : checkTreeNode 11 72 11 [6,5,8,0,1,3,0,10,7,2] [] [] t149983 = true := by
  decide +kernel
def t149982 : CertTree := (.conflictDup 1 3 5 7)
theorem t149982_ok : checkTreeNode 11 72 11 [6,5,8,0,1,3,10,0,7,2] [] [] t149982 = true := by
  decide +kernel
def t149981 : CertTree := (.conflictDup 0 2 3 5)
theorem t149981_ok : checkTreeNode 11 72 11 [6,5,8,10,1,3,0,0,7,2] [] [] t149981 = true := by
  decide +kernel
def t149980 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149980_ok : checkTreeNode 11 72 11 [6,5,8,0,1,3,0,0,7,2] [10] [] t149980 = true := by
  decide +kernel
def t149979 : CertTree := (.advance 0 2 t182905)
theorem t149979_ok : checkTreeNode 11 72 11 [6,5,9,0,1,3,0,7,8,2] [] [] t149979 = true := by
  dsimp only [t149979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182905_ok]
  decide +kernel
def t149978 : CertTree := (.advance 0 2 t182904)
theorem t149978_ok : checkTreeNode 11 72 11 [6,5,7,0,1,3,0,9,8,2] [] [] t149978 = true := by
  dsimp only [t149978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182904_ok]
  decide +kernel
def t149977 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t149977_ok : checkTreeNode 11 72 11 [5,7,0,0,1,3,10,9,6,2] [] [] t149977 = true := by
  decide +kernel
def t149976 : CertTree := (.dual 10005 [(667,p 0xa94730a39441c83c618830c2),(1333,p 0x18c6)] [])
theorem t149976_ok : checkTreeNode 11 72 11 [5,7,0,10,1,3,0,9,6,2] [] [] t149976 = true := by
  decide +kernel
def t149975 : CertTree := (.conflictDup 1 3 7 10)
theorem t149975_ok : checkTreeNode 11 72 11 [5,7,10,0,1,3,0,9,6,2] [] [] t149975 = true := by
  decide +kernel
def t149974 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149974_ok : checkTreeNode 11 72 11 [5,7,0,0,1,3,0,9,6,2] [10] [] t149974 = true := by
  decide +kernel
def t149973 : CertTree := (.conflictDup 1 3 7 9)
theorem t149973_ok : checkTreeNode 11 72 11 [5,7,9,0,1,3,0,10,6,2] [] [] t149973 = true := by
  decide +kernel
def t149972 : CertTree := (.branch false t182901 [(3,t182902),(7,t182903)])
theorem t149972_ok : checkTreeNode 11 72 11 [5,7,9,0,1,3,10,0,6,2] [] [] t149972 = true := by
  dsimp only [t149972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182901_ok,t182902_ok,t182903_ok]
  decide +kernel
def t149971 : CertTree := (.dual 10000 [(909,p 0x1544739839ca),(6364,p 0x2239ce)] [])
theorem t149971_ok : checkTreeNode 11 72 11 [5,7,9,10,1,3,0,0,6,2] [] [] t149971 = true := by
  decide +kernel
def t149970 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149970_ok : checkTreeNode 11 72 11 [5,7,9,0,1,3,0,0,6,2] [10] [] t149970 = true := by
  decide +kernel
def t149969 : CertTree := (.branch false t182898 [(3,t182899),(6,t182900)])
theorem t149969_ok : checkTreeNode 11 72 11 [5,7,6,0,1,3,0,9,8,2] [] [] t149969 = true := by
  dsimp only [t149969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182898_ok,t182899_ok,t182900_ok]
  decide +kernel
def t149968 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t149968_ok : checkTreeNode 11 72 11 [5,6,0,0,1,3,10,8,7,2] [] [] t149968 = true := by
  decide +kernel
def t149967 : CertTree := (.conflictDup 0 2 3 5)
theorem t149967_ok : checkTreeNode 11 72 11 [5,6,0,10,1,3,0,8,7,2] [] [] t149967 = true := by
  decide +kernel
def t149966 : CertTree := (.advance 0 2 t182897)
theorem t149966_ok : checkTreeNode 11 72 11 [5,6,10,0,1,3,0,8,7,2] [] [] t149966 = true := by
  dsimp only [t149966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182897_ok]
  decide +kernel
def t149965 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149965_ok : checkTreeNode 11 72 11 [5,6,0,0,1,3,0,8,7,2] [10] [] t149965 = true := by
  decide +kernel
def t149964 : CertTree := (.conflictDup 0 3 7 10)
theorem t149964_ok : checkTreeNode 11 72 11 [5,6,8,0,1,3,0,10,7,2] [] [] t149964 = true := by
  decide +kernel
def t149963 : CertTree := (.conflictDup 1 3 4 7)
theorem t149963_ok : checkTreeNode 11 72 11 [5,6,8,0,1,3,10,0,7,2] [] [] t149963 = true := by
  decide +kernel
def t149962 : CertTree := (.conflictDup 1 3 3 6)
theorem t149962_ok : checkTreeNode 11 72 11 [5,6,8,10,1,3,0,0,7,2] [] [] t149962 = true := by
  decide +kernel
def t149961 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149961_ok : checkTreeNode 11 72 11 [5,6,8,0,1,3,0,0,7,2] [10] [] t149961 = true := by
  decide +kernel
def t149960 : CertTree := (.advance 0 2 t182896)
theorem t149960_ok : checkTreeNode 11 72 11 [5,6,7,0,1,3,0,9,8,2] [] [] t149960 = true := by
  dsimp only [t149960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182896_ok]
  decide +kernel
def t110767 : CertTree := (.branch false t149984 [(2,t149985),(3,t149986),(6,t149987)])
theorem t110767_ok : checkTreeNode 11 72 10 [6,5,0,0,1,3,0,8,7,2] [] [] t110767 = true := by
  dsimp only [t110767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149984_ok,t149985_ok,t149986_ok,t149987_ok]
  decide +kernel
def t110766 : CertTree := (.branch false t149980 [(3,t149981),(6,t149982),(7,t149983)])
theorem t110766_ok : checkTreeNode 11 72 10 [6,5,8,0,1,3,0,0,7,2] [] [] t110766 = true := by
  dsimp only [t110766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149980_ok,t149981_ok,t149982_ok,t149983_ok]
  decide +kernel
def t110765 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t110765_ok : checkTreeNode 11 72 10 [6,5,0,0,1,3,9,7,8,2] [] [] t110765 = true := by
  decide +kernel
def t110764 : CertTree := (.conflictDup 3 5 8 10)
theorem t110764_ok : checkTreeNode 11 72 10 [6,5,0,9,1,3,0,7,8,2] [] [] t110764 = true := by
  decide +kernel
def t110763 : CertTree := (.advance 8 10 t149979)
theorem t110763_ok : checkTreeNode 11 72 10 [6,5,9,0,1,3,0,7,8,2] [] [] t110763 = true := by
  dsimp only [t110763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149979_ok]
  decide +kernel
def t110762 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110762_ok : checkTreeNode 11 72 10 [6,5,0,0,1,3,0,7,8,2] [9] [] t110762 = true := by
  decide +kernel
def t110761 : CertTree := (.advance 8 10 t149978)
theorem t110761_ok : checkTreeNode 11 72 10 [6,5,7,0,1,3,0,9,8,2] [] [] t110761 = true := by
  dsimp only [t110761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149978_ok]
  decide +kernel
def t110760 : CertTree := (.conflictDup 1 3 5 7)
theorem t110760_ok : checkTreeNode 11 72 10 [6,5,7,0,1,3,9,0,8,2] [] [] t110760 = true := by
  decide +kernel
def t110759 : CertTree := (.conflictDup 3 5 8 10)
theorem t110759_ok : checkTreeNode 11 72 10 [6,5,7,9,1,3,0,0,8,2] [] [] t110759 = true := by
  decide +kernel
def t110758 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t110758_ok : checkTreeNode 11 72 10 [6,5,7,0,1,3,0,0,8,2] [9] [] t110758 = true := by
  decide +kernel
def t110757 : CertTree := (.branch false t149974 [(2,t149975),(3,t149976),(6,t149977)])
theorem t110757_ok : checkTreeNode 11 72 10 [5,7,0,0,1,3,0,9,6,2] [] [] t110757 = true := by
  dsimp only [t110757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149974_ok,t149975_ok,t149976_ok,t149977_ok]
  decide +kernel
def t110756 : CertTree := (.conflictDup 0 2 5 7)
theorem t110756_ok : checkTreeNode 11 72 10 [5,7,0,0,1,3,9,0,6,2] [] [] t110756 = true := by
  decide +kernel
def t110755 : CertTree := (.dual 10005 [(667,p 0x2aa94730a39441c83c618830c2),(1333,p 0x842018c6)] [])
theorem t110755_ok : checkTreeNode 11 72 10 [5,7,0,9,1,3,0,0,6,2] [] [] t110755 = true := by
  decide +kernel
def t110754 : CertTree := (.branch false t149970 [(3,t149971),(6,t149972),(7,t149973)])
theorem t110754_ok : checkTreeNode 11 72 10 [5,7,9,0,1,3,0,0,6,2] [] [] t110754 = true := by
  dsimp only [t110754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149970_ok,t149971_ok,t149972_ok,t149973_ok]
  decide +kernel
def t110753 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110753_ok : checkTreeNode 11 72 10 [5,7,0,0,1,3,0,0,6,2] [9] [] t110753 = true := by
  decide +kernel
def t110752 : CertTree := (.conflictDup 0 2 5 7)
theorem t110752_ok : checkTreeNode 11 72 10 [5,7,0,0,1,3,9,6,8,2] [] [] t110752 = true := by
  decide +kernel
def t110751 : CertTree := (.conflictDup 3 5 8 10)
theorem t110751_ok : checkTreeNode 11 72 10 [5,7,0,9,1,3,0,6,8,2] [] [] t110751 = true := by
  decide +kernel
def t110750 : CertTree := (.conflictDup 1 3 7 10)
theorem t110750_ok : checkTreeNode 11 72 10 [5,7,9,0,1,3,0,6,8,2] [] [] t110750 = true := by
  decide +kernel
def t110749 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110749_ok : checkTreeNode 11 72 10 [5,7,0,0,1,3,0,6,8,2] [9] [] t110749 = true := by
  decide +kernel
def t110748 : CertTree := (.advance 8 10 t149969)
theorem t110748_ok : checkTreeNode 11 72 10 [5,7,6,0,1,3,0,9,8,2] [] [] t110748 = true := by
  dsimp only [t110748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149969_ok]
  decide +kernel
def t110747 : CertTree := (.conflictDup 0 2 5 7)
theorem t110747_ok : checkTreeNode 11 72 10 [5,7,6,0,1,3,9,0,8,2] [] [] t110747 = true := by
  decide +kernel
def t110746 : CertTree := (.conflictDup 3 5 8 10)
theorem t110746_ok : checkTreeNode 11 72 10 [5,7,6,9,1,3,0,0,8,2] [] [] t110746 = true := by
  decide +kernel
def t110745 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t110745_ok : checkTreeNode 11 72 10 [5,7,6,0,1,3,0,0,8,2] [9] [] t110745 = true := by
  decide +kernel
def t110744 : CertTree := (.branch false t149965 [(2,t149966),(3,t149967),(6,t149968)])
theorem t110744_ok : checkTreeNode 11 72 10 [5,6,0,0,1,3,0,8,7,2] [] [] t110744 = true := by
  dsimp only [t110744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149965_ok,t149966_ok,t149967_ok,t149968_ok]
  decide +kernel
def t110743 : CertTree := (.branch false t149961 [(3,t149962),(6,t149963),(7,t149964)])
theorem t110743_ok : checkTreeNode 11 72 10 [5,6,8,0,1,3,0,0,7,2] [] [] t110743 = true := by
  dsimp only [t110743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149961_ok,t149962_ok,t149963_ok,t149964_ok]
  decide +kernel
def t110742 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t110742_ok : checkTreeNode 11 72 10 [5,6,0,0,1,3,9,7,8,2] [] [] t110742 = true := by
  decide +kernel
def t110741 : CertTree := (.conflictDup 3 5 8 10)
theorem t110741_ok : checkTreeNode 11 72 10 [5,6,0,9,1,3,0,7,8,2] [] [] t110741 = true := by
  decide +kernel
def t110740 : CertTree := (.conflictDup 1 3 7 9)
theorem t110740_ok : checkTreeNode 11 72 10 [5,6,9,0,1,3,0,7,8,2] [] [] t110740 = true := by
  decide +kernel
def t110739 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110739_ok : checkTreeNode 11 72 10 [5,6,0,0,1,3,0,7,8,2] [9] [] t110739 = true := by
  decide +kernel
def t110738 : CertTree := (.conflictDup 0 2 8 10)
theorem t110738_ok : checkTreeNode 11 72 10 [5,6,8,0,1,3,0,7,9,2] [] [] t110738 = true := by
  decide +kernel
def t110737 : CertTree := (.conflictDup 0 3 5 8)
theorem t110737_ok : checkTreeNode 11 72 10 [5,6,8,0,1,3,9,7,0,2] [] [] t110737 = true := by
  decide +kernel
def t110736 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t110736_ok : checkTreeNode 11 72 10 [5,6,8,9,1,3,0,7,0,2] [] [] t110736 = true := by
  decide +kernel
def t110735 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110735_ok : checkTreeNode 11 72 10 [5,6,8,0,1,3,0,7,0,2] [9] [] t110735 = true := by
  decide +kernel
def t110734 : CertTree := (.advance 8 10 t149960)
theorem t110734_ok : checkTreeNode 11 72 10 [5,6,7,0,1,3,0,9,8,2] [] [] t110734 = true := by
  dsimp only [t110734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149960_ok]
  decide +kernel
def t110733 : CertTree := (.conflictDup 1 3 4 7)
theorem t110733_ok : checkTreeNode 11 72 10 [5,6,7,0,1,3,9,0,8,2] [] [] t110733 = true := by
  decide +kernel
def t110732 : CertTree := (.conflictDup 3 5 8 10)
theorem t110732_ok : checkTreeNode 11 72 10 [5,6,7,9,1,3,0,0,8,2] [] [] t110732 = true := by
  decide +kernel
def t110731 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t110731_ok : checkTreeNode 11 72 10 [5,6,7,0,1,3,0,0,8,2] [9] [] t110731 = true := by
  decide +kernel
def t110730 : CertTree := (.conflictDup 0 2 8 10)
theorem t110730_ok : checkTreeNode 11 72 10 [5,6,7,0,1,3,0,8,9,2] [] [] t110730 = true := by
  decide +kernel
def t110729 : CertTree := (.conflictDup 1 3 4 7)
theorem t110729_ok : checkTreeNode 11 72 10 [5,6,7,0,1,3,9,8,0,2] [] [] t110729 = true := by
  decide +kernel
def t110728 : CertTree := (.conflictDup 1 3 3 6)
theorem t110728_ok : checkTreeNode 11 72 10 [5,6,7,9,1,3,0,8,0,2] [] [] t110728 = true := by
  decide +kernel
def t110727 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110727_ok : checkTreeNode 11 72 10 [5,6,7,0,1,3,0,8,0,2] [9] [] t110727 = true := by
  decide +kernel
def t71062 : CertTree := (.advance 8 10 t110767)
theorem t71062_ok : checkTreeNode 11 72 9 [6,5,0,0,1,3,0,8,7,2] [] [] t71062 = true := by
  dsimp only [t71062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110767_ok]
  decide +kernel
def t71061 : CertTree := (.conflictDup 0 2 5 7)
theorem t71061_ok : checkTreeNode 11 72 9 [6,5,0,0,1,3,8,0,7,2] [] [] t71061 = true := by
  decide +kernel
def t71060 : CertTree := (.conflictDup 3 5 8 10)
theorem t71060_ok : checkTreeNode 11 72 9 [6,5,0,8,1,3,0,0,7,2] [] [] t71060 = true := by
  decide +kernel
def t71059 : CertTree := (.advance 8 10 t110766)
theorem t71059_ok : checkTreeNode 11 72 9 [6,5,8,0,1,3,0,0,7,2] [] [] t71059 = true := by
  dsimp only [t71059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110766_ok]
  decide +kernel
def t71058 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71058_ok : checkTreeNode 11 72 9 [6,5,0,0,1,3,0,0,7,2] [8] [] t71058 = true := by
  decide +kernel
def t71057 : CertTree := (.branch false t110762 [(2,t110763),(3,t110764),(6,t110765)])
theorem t71057_ok : checkTreeNode 11 72 9 [6,5,0,0,1,3,0,7,8,2] [] [] t71057 = true := by
  dsimp only [t71057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110762_ok,t110763_ok,t110764_ok,t110765_ok]
  decide +kernel
def t71056 : CertTree := (.conflictDup 0 2 5 7)
theorem t71056_ok : checkTreeNode 11 72 9 [6,5,0,0,1,3,8,7,0,2] [] [] t71056 = true := by
  decide +kernel
def t71055 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t71055_ok : checkTreeNode 11 72 9 [6,5,0,8,1,3,0,7,0,2] [] [] t71055 = true := by
  decide +kernel
def t71054 : CertTree := (.dual 15 [(1,p 0x54a4a0a94730a39488e41862083102)] [])
theorem t71054_ok : checkTreeNode 11 72 9 [6,5,8,0,1,3,0,7,0,2] [] [] t71054 = true := by
  decide +kernel
def t71053 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t71053_ok : checkTreeNode 11 72 9 [6,5,0,0,1,3,0,7,0,2] [8] [] t71053 = true := by
  decide +kernel
def t71052 : CertTree := (.branch false t110758 [(3,t110759),(6,t110760),(7,t110761)])
theorem t71052_ok : checkTreeNode 11 72 9 [6,5,7,0,1,3,0,0,8,2] [] [] t71052 = true := by
  dsimp only [t71052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110758_ok,t110759_ok,t110760_ok,t110761_ok]
  decide +kernel
def t71051 : CertTree := (.dual 15 [(1,p 0x54a4a0a94730a39488e41862083102)] [])
theorem t71051_ok : checkTreeNode 11 72 9 [6,5,7,0,1,3,0,8,0,2] [] [] t71051 = true := by
  decide +kernel
def t71050 : CertTree := (.conflictDup 0 2 5 7)
theorem t71050_ok : checkTreeNode 11 72 9 [6,5,7,0,1,3,8,0,0,2] [] [] t71050 = true := by
  decide +kernel
def t71049 : CertTree := (.conflictDup 1 3 3 6)
theorem t71049_ok : checkTreeNode 11 72 9 [6,5,7,8,1,3,0,0,0,2] [] [] t71049 = true := by
  decide +kernel
def t71048 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t71048_ok : checkTreeNode 11 72 9 [6,5,7,0,1,3,0,0,0,2] [8] [] t71048 = true := by
  decide +kernel
def t71047 : CertTree := (.branch false t110753 [(2,t110754),(3,t110755),(6,t110756),(7,t110757)])
theorem t71047_ok : checkTreeNode 11 72 9 [5,7,0,0,1,3,0,0,6,2] [] [] t71047 = true := by
  dsimp only [t71047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110753_ok,t110754_ok,t110755_ok,t110756_ok,t110757_ok]
  decide +kernel
def t71046 : CertTree := (.branch false t110749 [(2,t110750),(3,t110751),(6,t110752)])
theorem t71046_ok : checkTreeNode 11 72 9 [5,7,0,0,1,3,0,6,8,2] [] [] t71046 = true := by
  dsimp only [t71046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110749_ok,t110750_ok,t110751_ok,t110752_ok]
  decide +kernel
def t71045 : CertTree := (.conflictDup 0 2 4 7)
theorem t71045_ok : checkTreeNode 11 72 9 [5,7,0,0,1,3,8,6,0,2] [] [] t71045 = true := by
  decide +kernel
def t71044 : CertTree := (.conflictDup 0 2 3 6)
theorem t71044_ok : checkTreeNode 11 72 9 [5,7,0,8,1,3,0,6,0,2] [] [] t71044 = true := by
  decide +kernel
def t71043 : CertTree := (.dual 15 [(1,p 0x54a4a0a94730a39488e41862083102)] [])
theorem t71043_ok : checkTreeNode 11 72 9 [5,7,8,0,1,3,0,6,0,2] [] [] t71043 = true := by
  decide +kernel
def t71042 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t71042_ok : checkTreeNode 11 72 9 [5,7,0,0,1,3,0,6,0,2] [8] [] t71042 = true := by
  decide +kernel
def t71041 : CertTree := (.branch false t110745 [(3,t110746),(6,t110747),(7,t110748)])
theorem t71041_ok : checkTreeNode 11 72 9 [5,7,6,0,1,3,0,0,8,2] [] [] t71041 = true := by
  dsimp only [t71041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110745_ok,t110746_ok,t110747_ok,t110748_ok]
  decide +kernel
def t71040 : CertTree := (.dual 15 [(1,p 0x54a4a0a94730a39488e41862083102)] [])
theorem t71040_ok : checkTreeNode 11 72 9 [5,7,6,0,1,3,0,8,0,2] [] [] t71040 = true := by
  decide +kernel
def t71039 : CertTree := (.conflictDup 0 2 4 7)
theorem t71039_ok : checkTreeNode 11 72 9 [5,7,6,0,1,3,8,0,0,2] [] [] t71039 = true := by
  decide +kernel
def t71038 : CertTree := (.conflictDup 0 2 3 6)
theorem t71038_ok : checkTreeNode 11 72 9 [5,7,6,8,1,3,0,0,0,2] [] [] t71038 = true := by
  decide +kernel
def t71037 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t71037_ok : checkTreeNode 11 72 9 [5,7,6,0,1,3,0,0,0,2] [8] [] t71037 = true := by
  decide +kernel
def t71036 : CertTree := (.advance 8 10 t110744)
theorem t71036_ok : checkTreeNode 11 72 9 [5,6,0,0,1,3,0,8,7,2] [] [] t71036 = true := by
  dsimp only [t71036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110744_ok]
  decide +kernel
def t71035 : CertTree := (.conflictDup 0 2 5 7)
theorem t71035_ok : checkTreeNode 11 72 9 [5,6,0,0,1,3,8,0,7,2] [] [] t71035 = true := by
  decide +kernel
def t71034 : CertTree := (.conflictDup 3 5 8 10)
theorem t71034_ok : checkTreeNode 11 72 9 [5,6,0,8,1,3,0,0,7,2] [] [] t71034 = true := by
  decide +kernel
def t71033 : CertTree := (.advance 8 10 t110743)
theorem t71033_ok : checkTreeNode 11 72 9 [5,6,8,0,1,3,0,0,7,2] [] [] t71033 = true := by
  dsimp only [t71033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110743_ok]
  decide +kernel
def t71032 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71032_ok : checkTreeNode 11 72 9 [5,6,0,0,1,3,0,0,7,2] [8] [] t71032 = true := by
  decide +kernel
def t71031 : CertTree := (.branch false t110739 [(2,t110740),(3,t110741),(6,t110742)])
theorem t71031_ok : checkTreeNode 11 72 9 [5,6,0,0,1,3,0,7,8,2] [] [] t71031 = true := by
  dsimp only [t71031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110739_ok,t110740_ok,t110741_ok,t110742_ok]
  decide +kernel
def t71030 : CertTree := (.conflictDup 0 2 5 7)
theorem t71030_ok : checkTreeNode 11 72 9 [5,6,0,0,1,3,8,7,0,2] [] [] t71030 = true := by
  decide +kernel
def t71029 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t71029_ok : checkTreeNode 11 72 9 [5,6,0,8,1,3,0,7,0,2] [] [] t71029 = true := by
  decide +kernel
def t71028 : CertTree := (.branch false t110735 [(3,t110736),(6,t110737),(8,t110738)])
theorem t71028_ok : checkTreeNode 11 72 9 [5,6,8,0,1,3,0,7,0,2] [] [] t71028 = true := by
  dsimp only [t71028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110735_ok,t110736_ok,t110737_ok,t110738_ok]
  decide +kernel
def t71027 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t71027_ok : checkTreeNode 11 72 9 [5,6,0,0,1,3,0,7,0,2] [8] [] t71027 = true := by
  decide +kernel
def t71026 : CertTree := (.branch false t110731 [(3,t110732),(6,t110733),(7,t110734)])
theorem t71026_ok : checkTreeNode 11 72 9 [5,6,7,0,1,3,0,0,8,2] [] [] t71026 = true := by
  dsimp only [t71026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110731_ok,t110732_ok,t110733_ok,t110734_ok]
  decide +kernel
def t71025 : CertTree := (.branch false t110727 [(3,t110728),(6,t110729),(8,t110730)])
theorem t71025_ok : checkTreeNode 11 72 9 [5,6,7,0,1,3,0,8,0,2] [] [] t71025 = true := by
  dsimp only [t71025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110727_ok,t110728_ok,t110729_ok,t110730_ok]
  decide +kernel
def t71024 : CertTree := (.conflictDup 0 2 5 7)
theorem t71024_ok : checkTreeNode 11 72 9 [5,6,7,0,1,3,8,0,0,2] [] [] t71024 = true := by
  decide +kernel
def t71023 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t71023_ok : checkTreeNode 11 72 9 [5,6,7,8,1,3,0,0,0,2] [] [] t71023 = true := by
  decide +kernel
def t71022 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t71022_ok : checkTreeNode 11 72 9 [5,6,7,0,1,3,0,0,0,2] [8] [] t71022 = true := by
  decide +kernel
def t39092 : CertTree := (.branch false t71058 [(2,t71059),(3,t71060),(6,t71061),(7,t71062)])
theorem t39092_ok : checkTreeNode 11 72 8 [6,5,0,0,1,3,0,0,7,2] [] [] t39092 = true := by
  dsimp only [t39092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71058_ok,t71059_ok,t71060_ok,t71061_ok,t71062_ok]
  decide +kernel
def t39091 : CertTree := (.branch false t71053 [(2,t71054),(3,t71055),(6,t71056),(8,t71057)])
theorem t39091_ok : checkTreeNode 11 72 8 [6,5,0,0,1,3,0,7,0,2] [] [] t39091 = true := by
  dsimp only [t39091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71053_ok,t71054_ok,t71055_ok,t71056_ok,t71057_ok]
  decide +kernel
def t39090 : CertTree := (.conflictDup 0 2 4 7)
theorem t39090_ok : checkTreeNode 11 72 8 [6,5,0,0,1,3,7,0,0,2] [] [] t39090 = true := by
  decide +kernel
def t39089 : CertTree := (.conflictDup 0 2 3 6)
theorem t39089_ok : checkTreeNode 11 72 8 [6,5,0,7,1,3,0,0,0,2] [] [] t39089 = true := by
  decide +kernel
def t39088 : CertTree := (.branch false t71048 [(3,t71049),(6,t71050),(7,t71051),(8,t71052)])
theorem t39088_ok : checkTreeNode 11 72 8 [6,5,7,0,1,3,0,0,0,2] [] [] t39088 = true := by
  dsimp only [t39088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71048_ok,t71049_ok,t71050_ok,t71051_ok,t71052_ok]
  decide +kernel
def t39087 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t39087_ok : checkTreeNode 11 72 8 [6,5,0,0,1,3,0,0,0,2] [7] [] t39087 = true := by
  decide +kernel
def t39086 : CertTree := (.dual 9997 [(714,p 0x2a51cc28e52269a3082),(1429,p 0xe1084),(1428,p 0x1084)] [])
theorem t39086_ok : checkTreeNode 11 72 8 [5,0,0,0,1,3,0,7,6,2] [] [] t39086 = true := by
  decide +kernel
def t39085 : CertTree := (.dual 9999 [(625,p 0x54a41c520c29051e79a3082),(208,p 0x54a41c520c29051e58e1882),(834,p 0x38a1082)] [])
theorem t39085_ok : checkTreeNode 11 72 8 [5,0,0,0,1,3,7,0,6,2] [] [] t39085 = true := by
  decide +kernel
def t39084 : CertTree := (.conflictDup 3 5 8 10)
theorem t39084_ok : checkTreeNode 11 72 8 [5,0,0,7,1,3,0,0,6,2] [] [] t39084 = true := by
  decide +kernel
def t39083 : CertTree := (.dual 9997 [(714,p 0x55528e614728f1c831a3082),(1429,p 0x84201084),(1428,p 0x1084)] [])
theorem t39083_ok : checkTreeNode 11 72 8 [5,0,7,0,1,3,0,0,6,2] [] [] t39083 = true := by
  decide +kernel
def t39082 : CertTree := (.advance 8 10 t71047)
theorem t39082_ok : checkTreeNode 11 72 8 [5,7,0,0,1,3,0,0,6,2] [] [] t39082 = true := by
  dsimp only [t39082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71047_ok]
  decide +kernel
def t39081 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t39081_ok : checkTreeNode 11 72 8 [5,0,0,0,1,3,0,0,6,2] [7] [] t39081 = true := by
  decide +kernel
def t39080 : CertTree := (.dual 9997 [(714,p 0x2a51cc28e52269a3082),(1429,p 0xe1084)] [])
theorem t39080_ok : checkTreeNode 11 72 8 [5,0,0,0,1,3,0,6,7,2] [] [] t39080 = true := by
  decide +kernel
def t39079 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t39079_ok : checkTreeNode 11 72 8 [5,0,0,0,1,3,7,6,0,2] [] [] t39079 = true := by
  decide +kernel
def t39078 : CertTree := (.dual 9998 [(714,p 0xa94941528e614728839069a3082),(1429,p 0xa4a438a1082)] [])
theorem t39078_ok : checkTreeNode 11 72 8 [5,0,0,7,1,3,0,6,0,2] [] [] t39078 = true := by
  decide +kernel
def t39077 : CertTree := (.dual 10005 [(667,p 0xa94941528e61472911c831a3082),(3333,p 0x94a41084)] [])
theorem t39077_ok : checkTreeNode 11 72 8 [5,0,7,0,1,3,0,6,0,2] [] [] t39077 = true := by
  decide +kernel
def t39076 : CertTree := (.branch false t71042 [(2,t71043),(3,t71044),(6,t71045),(8,t71046)])
theorem t39076_ok : checkTreeNode 11 72 8 [5,7,0,0,1,3,0,6,0,2] [] [] t39076 = true := by
  dsimp only [t39076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71042_ok,t71043_ok,t71044_ok,t71045_ok,t71046_ok]
  decide +kernel
def t39075 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t39075_ok : checkTreeNode 11 72 8 [5,0,0,0,1,3,0,6,0,2] [7] [] t39075 = true := by
  decide +kernel
def t39074 : CertTree := (.dual 9997 [(714,p 0x55528e614728f1c831a3082),(1429,p 0x84201084)] [])
theorem t39074_ok : checkTreeNode 11 72 8 [5,0,6,0,1,3,0,0,7,2] [] [] t39074 = true := by
  decide +kernel
def t39073 : CertTree := (.dual 10005 [(667,p 0xa94941528e61472911c831a3082),(3333,p 0x94a41084)] [])
theorem t39073_ok : checkTreeNode 11 72 8 [5,0,6,0,1,3,0,7,0,2] [] [] t39073 = true := by
  decide +kernel
def t39072 : CertTree := (.dual 13 [(1,p 0xaaa520e290614828f1c831a2882),(1,p 0x1521080e1882)] [])
theorem t39072_ok : checkTreeNode 11 72 8 [5,0,6,0,1,3,7,0,0,2] [] [] t39072 = true := by
  decide +kernel
def t39071 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t39071_ok : checkTreeNode 11 72 8 [5,0,6,7,1,3,0,0,0,2] [] [] t39071 = true := by
  decide +kernel
def t39070 : CertTree := (.branch false t71037 [(3,t71038),(6,t71039),(7,t71040),(8,t71041)])
theorem t39070_ok : checkTreeNode 11 72 8 [5,7,6,0,1,3,0,0,0,2] [] [] t39070 = true := by
  dsimp only [t39070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71037_ok,t71038_ok,t71039_ok,t71040_ok,t71041_ok]
  decide +kernel
def t39069 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t39069_ok : checkTreeNode 11 72 8 [5,0,6,0,1,3,0,0,0,2] [7] [] t39069 = true := by
  decide +kernel
def t39068 : CertTree := (.branch false t71032 [(2,t71033),(3,t71034),(6,t71035),(7,t71036)])
theorem t39068_ok : checkTreeNode 11 72 8 [5,6,0,0,1,3,0,0,7,2] [] [] t39068 = true := by
  dsimp only [t39068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71032_ok,t71033_ok,t71034_ok,t71035_ok,t71036_ok]
  decide +kernel
def t39067 : CertTree := (.branch false t71027 [(2,t71028),(3,t71029),(6,t71030),(8,t71031)])
theorem t39067_ok : checkTreeNode 11 72 8 [5,6,0,0,1,3,0,7,0,2] [] [] t39067 = true := by
  dsimp only [t39067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71027_ok,t71028_ok,t71029_ok,t71030_ok,t71031_ok]
  decide +kernel
def t39066 : CertTree := (.conflictDup 0 2 4 7)
theorem t39066_ok : checkTreeNode 11 72 8 [5,6,0,0,1,3,7,0,0,2] [] [] t39066 = true := by
  decide +kernel
def t39065 : CertTree := (.conflictDup 0 2 3 6)
theorem t39065_ok : checkTreeNode 11 72 8 [5,6,0,7,1,3,0,0,0,2] [] [] t39065 = true := by
  decide +kernel
def t39064 : CertTree := (.branch false t71022 [(3,t71023),(6,t71024),(7,t71025),(8,t71026)])
theorem t39064_ok : checkTreeNode 11 72 8 [5,6,7,0,1,3,0,0,0,2] [] [] t39064 = true := by
  dsimp only [t39064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71022_ok,t71023_ok,t71024_ok,t71025_ok,t71026_ok]
  decide +kernel
def t39063 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t39063_ok : checkTreeNode 11 72 8 [5,6,0,0,1,3,0,0,0,2] [7] [] t39063 = true := by
  decide +kernel
def t18839 : CertTree := (.dual 13 [(1,p 0xaaa51cc28e51e68c310d),(1,p 0x2108063183)] [])
theorem t18839_ok : checkTreeNode 11 72 7 [0,5,0,0,1,3,0,0,6,2] [] [] t18839 = true := by
  decide +kernel
def t18838 : CertTree := (.dual 9998 [(714,p 0x1529282a51cc28e52268c310d),(1429,p 0x2929063185)] [])
theorem t18838_ok : checkTreeNode 11 72 7 [0,5,0,0,1,3,0,6,0,2] [] [] t18838 = true := by
  decide +kernel
def t18837 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t18837_ok : checkTreeNode 11 72 7 [0,5,0,0,1,3,6,0,0,2] [] [] t18837 = true := by
  decide +kernel
def t18836 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t18836_ok : checkTreeNode 11 72 7 [0,5,0,6,1,3,0,0,0,2] [] [] t18836 = true := by
  decide +kernel
def t18835 : CertTree := (.dual 9998 [(714,p 0x1555528e614728f1c830c410d),(1429,p 0xa908405)] [])
theorem t18835_ok : checkTreeNode 11 72 7 [0,5,6,0,1,3,0,0,0,2] [] [] t18835 = true := by
  decide +kernel
def t18834 : CertTree := (.branch false t39087 [(2,t39088),(3,t39089),(6,t39090),(7,t39091),(8,t39092)])
theorem t18834_ok : checkTreeNode 11 72 7 [6,5,0,0,1,3,0,0,0,2] [] [] t18834 = true := by
  dsimp only [t18834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39087_ok,t39088_ok,t39089_ok,t39090_ok,t39091_ok,t39092_ok]
  decide +kernel
def t18833 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e68a310b),(2,p 0x2aaaa41cc1ce51a5883109),(2,p 0x1554f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t18833_ok : checkTreeNode 11 72 7 [0,5,0,0,1,3,0,0,0,2] [6] [] t18833 = true := by
  decide +kernel
def t18832 : CertTree := (.branch false t39081 [(1,t39082),(2,t39083),(3,t39084),(6,t39085),(7,t39086)])
theorem t18832_ok : checkTreeNode 11 72 7 [5,0,0,0,1,3,0,0,6,2] [] [] t18832 = true := by
  dsimp only [t18832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39081_ok,t39082_ok,t39083_ok,t39084_ok,t39085_ok,t39086_ok]
  decide +kernel
def t18831 : CertTree := (.branch false t39075 [(1,t39076),(2,t39077),(3,t39078),(6,t39079),(8,t39080)])
theorem t18831_ok : checkTreeNode 11 72 7 [5,0,0,0,1,3,0,6,0,2] [] [] t18831 = true := by
  dsimp only [t18831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39075_ok,t39076_ok,t39077_ok,t39078_ok,t39079_ok,t39080_ok]
  decide +kernel
def t18830 : CertTree := (.dual 9999 [(650,p 0x1554a41c520c29052279a2882),(31,p 0x1554a41c520c29051e68e1882),(341,p 0x1521081638a1082),(836,p 0x54842038a1082),(835,p 0x94a438a1082)] [])
theorem t18830_ok : checkTreeNode 11 72 7 [5,0,0,0,1,3,6,0,0,2] [] [] t18830 = true := by
  decide +kernel
def t18829 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t18829_ok : checkTreeNode 11 72 7 [5,0,0,6,1,3,0,0,0,2] [] [] t18829 = true := by
  decide +kernel
def t18828 : CertTree := (.branch false t39069 [(1,t39070),(3,t39071),(6,t39072),(7,t39073),(8,t39074)])
theorem t18828_ok : checkTreeNode 11 72 7 [5,0,6,0,1,3,0,0,0,2] [] [] t18828 = true := by
  dsimp only [t18828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39069_ok,t39070_ok,t39071_ok,t39072_ok,t39073_ok,t39074_ok]
  decide +kernel
def t18827 : CertTree := (.branch false t39063 [(2,t39064),(3,t39065),(6,t39066),(7,t39067),(8,t39068)])
theorem t18827_ok : checkTreeNode 11 72 7 [5,6,0,0,1,3,0,0,0,2] [] [] t18827 = true := by
  dsimp only [t18827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39063_ok,t39064_ok,t39065_ok,t39066_ok,t39067_ok,t39068_ok]
  decide +kernel
def t18826 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t18826_ok : checkTreeNode 11 72 7 [5,0,0,0,1,3,0,0,0,2] [6] [] t18826 = true := by
  decide +kernel
def t6865 : CertTree := (.dual 10005 [(667,p 0x1554a39851ca44f34d),(1333,p 0x108407143),(2000,p 0x143)] [])
theorem t6865_ok : checkTreeNode 11 72 6 [0,0,0,0,1,3,0,0,5,2] [] [] t6865 = true := by
  decide +kernel
def t6864 : CertTree := (.dual 9998 [(714,p 0x2a525054a39851ca44d34d),(1429,p 0x149487143)] [])
theorem t6864_ok : checkTreeNode 11 72 6 [0,0,0,0,1,3,0,5,0,2] [] [] t6864 = true := by
  decide +kernel
def t6863 : CertTree := (.dual 10005 [(556,p 0x2aa94838a418520a3cd34d),(555,p 0x2a52103471c7),(556,p 0x2a52102c71c7),(3333,p 0x3)] [])
theorem t6863_ok : checkTreeNode 11 72 6 [0,0,0,0,1,3,5,0,0,2] [] [] t6863 = true := by
  decide +kernel
def t6862 : CertTree := (.dual 10005 [(556,p 0x2aaaa51cc28e50e720d34d),(555,p 0x1554f1ce60e72871c7),(556,p 0xaaa78e73071c7),(3333,p 0x3)] [])
theorem t6862_ok : checkTreeNode 11 72 6 [0,0,0,5,1,3,0,0,0,2] [] [] t6862 = true := by
  decide +kernel
def t6861 : CertTree := (.dual 9998 [(714,p 0x2aaaa51cc28e51e390634d),(1429,p 0x2a4210143)] [])
theorem t6861_ok : checkTreeNode 11 72 6 [0,0,5,0,1,3,0,0,0,2] [] [] t6861 = true := by
  decide +kernel
def t6860 : CertTree := (.branch false t18833 [(0,t18834),(2,t18835),(3,t18836),(6,t18837),(7,t18838),(8,t18839)])
theorem t6860_ok : checkTreeNode 11 72 6 [0,5,0,0,1,3,0,0,0,2] [] [] t6860 = true := by
  dsimp only [t6860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18833_ok,t18834_ok,t18835_ok,t18836_ok,t18837_ok,t18838_ok,t18839_ok]
  decide +kernel
def t6859 : CertTree := (.branch false t18826 [(1,t18827),(2,t18828),(3,t18829),(6,t18830),(7,t18831),(8,t18832)])
theorem t6859_ok : checkTreeNode 11 72 6 [5,0,0,0,1,3,0,0,0,2] [] [] t6859 = true := by
  dsimp only [t6859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18826_ok,t18827_ok,t18828_ok,t18829_ok,t18830_ok,t18831_ok,t18832_ok]
  decide +kernel
def t6858 : CertTree := (.dual 30 [(1,p 0x55554a39841ca3cd2cb),(2,p 0x55554839839ca34b249),(2,p 0x2aa9e39cc2c71c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t6858_ok : checkTreeNode 11 72 6 [0,0,0,0,1,3,0,0,0,2] [5] [] t6858 = true := by
  decide +kernel
def t1950 : CertTree := (.branch false t6858 [(0,t6859),(1,t6860),(2,t6861),(3,t6862),(6,t6863),(7,t6864),(8,t6865)])
theorem t1950_ok : checkTreeNode 11 72 5 [0,0,0,0,1,3,0,0,0,2] [] [] t1950 = true := by
  dsimp only [t1950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6858_ok,t6859_ok,t6860_ok,t6861_ok,t6862_ok,t6863_ok,t6864_ok,t6865_ok]
  decide +kernel
def t402 : CertTree := (.dual 10000 [(263,p 0x5555554c731439881cc3162882),(921,p 0x555555446314318818c3122082),(132,p 0x5555533c6314318818c3122082),(263,p 0x5554d11cc6122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t402_ok : checkTreeNode 11 72 5 [1,0,2,4,3,0,0,0,0,0] [] [] t402 = true := by
  decide +kernel
def t401 : CertTree := (.dual 8 [(1,p 0x5555513c631458a41842082102),(1,p 0x1555144f18c5122106),(2,p 0xaa689e318c),(1,p 0x5294)] [])
theorem t401_ok : checkTreeNode 11 72 5 [1,4,2,0,3,0,0,0,0,0] [] [] t401 = true := by
  decide +kernel
def t400 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f1883162882),(2,p 0xaaaaaa88e628d1483122082),(2,p 0x2aaaa79e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t400_ok : checkTreeNode 11 72 5 [1,0,2,0,3,0,0,0,0,0] [4] [] t400 = true := by
  decide +kernel
def t384 : CertTree := (.dual 8 [(1,p 0xaaaaa279a58a41842082102),(1,p 0x2aaa289e6922106),(2,p 0x2a9a279a294a),(1,p 0x5294)] [])
theorem t384_ok : checkTreeNode 11 72 5 [1,2,4,0,0,0,0,0,0,0] [] [] t384 = true := by
  decide +kernel
def t383 : CertTree := (.dual 30 [(1,p 0x1555555544f34518828c2),(2,p 0x155555513cd2c418820c2),(2,p 0x155553cf34b1c318818c2),(1,p 0x1529291e6962108),(9,p 0x5294)] [])
theorem t383_ok : checkTreeNode 11 72 5 [1,2,0,0,0,0,0,0,0,0] [4] [] t383 = true := by
  decide +kernel
def t379 : CertTree := (.advance 4 6 t1950)
theorem t379_ok : checkTreeNode 11 72 4 [0,0,0,0,1,3,0,0,0,2] [] [] t379 = true := by
  dsimp only [t379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1950_ok]
  decide +kernel
end Pure11L72
