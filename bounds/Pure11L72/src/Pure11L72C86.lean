import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226093 : CertTree := (.conflictDup 3 7 7 9)
theorem t226093_ok : checkTreeNode 11 72 16 [1,4,0,8,2,9,3,15,7,6] [] [] t226093 = true := by
  decide +kernel
def t226092 : CertTree := (.conflictDup 1 3 3 6)
theorem t226092_ok : checkTreeNode 11 72 16 [1,4,15,8,2,9,3,0,7,6] [] [] t226092 = true := by
  decide +kernel
def t226091 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t226091_ok : checkTreeNode 11 72 16 [1,4,0,8,2,9,3,0,7,6] [15] [] t226091 = true := by
  decide +kernel
def t220890 : CertTree := (.conflictDup 5 7 7 9)
theorem t220890_ok : checkTreeNode 11 72 15 [1,6,4,0,2,14,3,9,8,5] [] [] t220890 = true := by
  decide +kernel
def t220889 : CertTree := (.conflictDup 0 4 6 10)
theorem t220889_ok : checkTreeNode 11 72 15 [1,6,4,14,2,0,3,9,8,5] [] [] t220889 = true := by
  decide +kernel
def t220888 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220888_ok : checkTreeNode 11 72 15 [1,6,4,0,2,0,3,9,8,5] [14] [] t220888 = true := by
  decide +kernel
def t220887 : CertTree := (.branch false t226091 [(2,t226092),(7,t226093)])
theorem t220887_ok : checkTreeNode 11 72 15 [1,4,0,8,2,9,3,0,7,6] [] [] t220887 = true := by
  dsimp only [t220887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226091_ok,t226092_ok,t226093_ok]
  decide +kernel
def t208989 : CertTree := (.conflictDup 4 6 8 10)
theorem t208989_ok : checkTreeNode 11 72 14 [1,7,4,0,2,13,3,6,10,5] [] [] t208989 = true := by
  decide +kernel
def t208988 : CertTree := (.conflictDup 3 5 8 10)
theorem t208988_ok : checkTreeNode 11 72 14 [1,7,4,13,2,0,3,6,10,5] [] [] t208988 = true := by
  decide +kernel
def t208987 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208987_ok : checkTreeNode 11 72 14 [1,7,4,0,2,0,3,6,10,5] [13] [] t208987 = true := by
  decide +kernel
def t208986 : CertTree := (.branch false t220888 [(3,t220889),(5,t220890)])
theorem t208986_ok : checkTreeNode 11 72 14 [1,6,4,0,2,0,3,9,8,5] [] [] t208986 = true := by
  dsimp only [t208986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220888_ok,t220889_ok,t220890_ok]
  decide +kernel
def t208985 : CertTree := (.advance 4 7 t220887)
theorem t208985_ok : checkTreeNode 11 72 14 [1,4,0,8,2,9,3,0,7,6] [] [] t208985 = true := by
  dsimp only [t208985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220887_ok]
  decide +kernel
def t208984 : CertTree := (.conflictDup 4 6 8 10)
theorem t208984_ok : checkTreeNode 11 72 14 [1,4,6,0,2,13,3,9,8,7] [] [] t208984 = true := by
  decide +kernel
def t208983 : CertTree := (.conflictDup 3 5 8 10)
theorem t208983_ok : checkTreeNode 11 72 14 [1,4,6,13,2,0,3,9,8,7] [] [] t208983 = true := by
  decide +kernel
def t208982 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208982_ok : checkTreeNode 11 72 14 [1,4,6,0,2,0,3,9,8,7] [13] [] t208982 = true := by
  decide +kernel
def t208981 : CertTree := (.conflictDup 4 6 8 10)
theorem t208981_ok : checkTreeNode 11 72 14 [1,4,6,0,2,13,3,9,7,8] [] [] t208981 = true := by
  decide +kernel
def t208980 : CertTree := (.conflictDup 3 5 8 10)
theorem t208980_ok : checkTreeNode 11 72 14 [1,4,6,13,2,0,3,9,7,8] [] [] t208980 = true := by
  decide +kernel
def t208979 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208979_ok : checkTreeNode 11 72 14 [1,4,6,0,2,0,3,9,7,8] [13] [] t208979 = true := by
  decide +kernel
def t186289 : CertTree := (.branch false t208987 [(3,t208988),(5,t208989)])
theorem t186289_ok : checkTreeNode 11 72 13 [1,7,4,0,2,0,3,6,10,5] [] [] t186289 = true := by
  dsimp only [t186289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208987_ok,t208988_ok,t208989_ok]
  decide +kernel
def t186288 : CertTree := (.advance 8 10 t208986)
theorem t186288_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,3,9,8,5] [] [] t186288 = true := by
  dsimp only [t186288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208986_ok]
  decide +kernel
def t186287 : CertTree := (.conflictDup 5 7 8 10)
theorem t186287_ok : checkTreeNode 11 72 13 [1,5,4,0,2,12,3,11,8,7] [] [] t186287 = true := by
  decide +kernel
def t186286 : CertTree := (.conflictDup 0 4 6 9)
theorem t186286_ok : checkTreeNode 11 72 13 [1,5,4,12,2,0,3,11,8,7] [] [] t186286 = true := by
  decide +kernel
def t186285 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186285_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,3,11,8,7] [12] [] t186285 = true := by
  decide +kernel
def t186284 : CertTree := (.conflictDup 5 7 8 10)
theorem t186284_ok : checkTreeNode 11 72 13 [1,5,4,0,2,12,3,11,7,8] [] [] t186284 = true := by
  decide +kernel
def t186283 : CertTree := (.conflictDup 2 5 7 9)
theorem t186283_ok : checkTreeNode 11 72 13 [1,5,4,12,2,0,3,11,7,8] [] [] t186283 = true := by
  decide +kernel
def t186282 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186282_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,3,11,7,8] [12] [] t186282 = true := by
  decide +kernel
def t186281 : CertTree := (.advance 8 10 t208985)
theorem t186281_ok : checkTreeNode 11 72 13 [1,4,0,8,2,9,3,0,7,6] [] [] t186281 = true := by
  dsimp only [t186281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208985_ok]
  decide +kernel
def t186280 : CertTree := (.conflictDup 4 6 8 10)
theorem t186280_ok : checkTreeNode 11 72 13 [1,4,0,9,2,12,3,7,8,6] [] [] t186280 = true := by
  decide +kernel
def t186279 : CertTree := (.conflictDup 2 4 7 10)
theorem t186279_ok : checkTreeNode 11 72 13 [1,4,12,9,2,0,3,7,8,6] [] [] t186279 = true := by
  decide +kernel
def t186278 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186278_ok : checkTreeNode 11 72 13 [1,4,0,9,2,0,3,7,8,6] [12] [] t186278 = true := by
  decide +kernel
def t186277 : CertTree := (.branch false t208982 [(3,t208983),(5,t208984)])
theorem t186277_ok : checkTreeNode 11 72 13 [1,4,6,0,2,0,3,9,8,7] [] [] t186277 = true := by
  dsimp only [t186277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208982_ok,t208983_ok,t208984_ok]
  decide +kernel
def t186276 : CertTree := (.branch false t208979 [(3,t208980),(5,t208981)])
theorem t186276_ok : checkTreeNode 11 72 13 [1,4,6,0,2,0,3,9,7,8] [] [] t186276 = true := by
  dsimp only [t186276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208979_ok,t208980_ok,t208981_ok]
  decide +kernel
def t154974 : CertTree := (.advance 0 3 t186289)
theorem t154974_ok : checkTreeNode 11 72 12 [1,7,4,0,2,0,3,6,10,5] [] [] t154974 = true := by
  dsimp only [t154974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186289_ok]
  decide +kernel
def t154973 : CertTree := (.advance 6 8 t186288)
theorem t154973_ok : checkTreeNode 11 72 12 [1,6,4,0,2,0,3,9,8,5] [] [] t154973 = true := by
  dsimp only [t154973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186288_ok]
  decide +kernel
def t154972 : CertTree := (.branch false t186285 [(3,t186286),(5,t186287)])
theorem t154972_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,3,11,8,7] [] [] t154972 = true := by
  dsimp only [t154972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186285_ok,t186286_ok,t186287_ok]
  decide +kernel
def t154971 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t154971_ok : checkTreeNode 11 72 12 [1,5,4,0,2,11,3,0,8,7] [] [] t154971 = true := by
  decide +kernel
def t154970 : CertTree := (.conflictDup 2 4 8 10)
theorem t154970_ok : checkTreeNode 11 72 12 [1,5,4,11,2,0,3,0,8,7] [] [] t154970 = true := by
  decide +kernel
def t154969 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154969_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,3,0,8,7] [11] [] t154969 = true := by
  decide +kernel
def t154968 : CertTree := (.branch false t186282 [(3,t186283),(5,t186284)])
theorem t154968_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,3,11,7,8] [] [] t154968 = true := by
  dsimp only [t154968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186282_ok,t186283_ok,t186284_ok]
  decide +kernel
def t154967 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t154967_ok : checkTreeNode 11 72 12 [1,5,4,0,2,11,3,0,7,8] [] [] t154967 = true := by
  decide +kernel
def t154966 : CertTree := (.conflictDup 2 4 8 10)
theorem t154966_ok : checkTreeNode 11 72 12 [1,5,4,11,2,0,3,0,7,8] [] [] t154966 = true := by
  decide +kernel
def t154965 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154965_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,3,0,7,8] [11] [] t154965 = true := by
  decide +kernel
def t154964 : CertTree := (.conflictDup 4 6 8 10)
theorem t154964_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,3,9,7,6] [] [] t154964 = true := by
  decide +kernel
def t154963 : CertTree := (.conflictDup 0 3 7 9)
theorem t154963_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,3,9,7,6] [] [] t154963 = true := by
  decide +kernel
def t154962 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154962_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,3,9,7,6] [11] [] t154962 = true := by
  decide +kernel
def t154961 : CertTree := (.advance 5 7 t186281)
theorem t154961_ok : checkTreeNode 11 72 12 [1,4,0,8,2,9,3,0,7,6] [] [] t154961 = true := by
  dsimp only [t154961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186281_ok]
  decide +kernel
def t154960 : CertTree := (.branch false t186278 [(2,t186279),(5,t186280)])
theorem t154960_ok : checkTreeNode 11 72 12 [1,4,0,9,2,0,3,7,8,6] [] [] t154960 = true := by
  dsimp only [t154960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186278_ok,t186279_ok,t186280_ok]
  decide +kernel
def t154959 : CertTree := (.conflictDup 4 7 7 9)
theorem t154959_ok : checkTreeNode 11 72 12 [1,4,8,0,2,11,3,7,9,6] [] [] t154959 = true := by
  decide +kernel
def t154958 : CertTree := (.conflictDup 1 5 6 10)
theorem t154958_ok : checkTreeNode 11 72 12 [1,4,8,11,2,0,3,7,9,6] [] [] t154958 = true := by
  decide +kernel
def t154957 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t154957_ok : checkTreeNode 11 72 12 [1,4,8,0,2,0,3,7,9,6] [11] [] t154957 = true := by
  decide +kernel
def t154956 : CertTree := (.conflictDup 5 7 8 10)
theorem t154956_ok : checkTreeNode 11 72 12 [1,4,0,7,2,11,3,10,8,6] [] [] t154956 = true := by
  decide +kernel
def t154955 : CertTree := (.conflictDup 1 5 7 10)
theorem t154955_ok : checkTreeNode 11 72 12 [1,4,11,7,2,0,3,10,8,6] [] [] t154955 = true := by
  decide +kernel
def t154954 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154954_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,3,10,8,6] [11] [] t154954 = true := by
  decide +kernel
def t154953 : CertTree := (.conflictDup 6 8 8 10)
theorem t154953_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,3,11,8,6] [] [] t154953 = true := by
  decide +kernel
def t154952 : CertTree := (.conflictDup 1 3 4 7)
theorem t154952_ok : checkTreeNode 11 72 12 [1,4,11,7,2,10,3,0,8,6] [] [] t154952 = true := by
  decide +kernel
def t154951 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154951_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,3,0,8,6] [11] [] t154951 = true := by
  decide +kernel
def t154950 : CertTree := (.conflictDup 4 6 8 10)
theorem t154950_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,3,9,6,7] [] [] t154950 = true := by
  decide +kernel
def t154949 : CertTree := (.conflictDup 1 3 7 9)
theorem t154949_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,3,9,6,7] [] [] t154949 = true := by
  decide +kernel
def t154948 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154948_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,3,9,6,7] [11] [] t154948 = true := by
  decide +kernel
def t154947 : CertTree := (.conflictDup 5 7 7 9)
theorem t154947_ok : checkTreeNode 11 72 12 [1,4,0,10,2,11,3,6,8,7] [] [] t154947 = true := by
  decide +kernel
def t154946 : CertTree := (.conflictDup 1 3 8 10)
theorem t154946_ok : checkTreeNode 11 72 12 [1,4,11,10,2,0,3,6,8,7] [] [] t154946 = true := by
  decide +kernel
def t154945 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154945_ok : checkTreeNode 11 72 12 [1,4,0,10,2,0,3,6,8,7] [11] [] t154945 = true := by
  decide +kernel
def t154944 : CertTree := (.conflictDup 4 7 7 9)
theorem t154944_ok : checkTreeNode 11 72 12 [1,4,8,0,2,11,3,6,10,7] [] [] t154944 = true := by
  decide +kernel
def t154943 : CertTree := (.conflictDup 1 4 7 10)
theorem t154943_ok : checkTreeNode 11 72 12 [1,4,8,11,2,0,3,6,10,7] [] [] t154943 = true := by
  decide +kernel
def t154942 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t154942_ok : checkTreeNode 11 72 12 [1,4,8,0,2,0,3,6,10,7] [11] [] t154942 = true := by
  decide +kernel
def t154941 : CertTree := (.advance 6 8 t186277)
theorem t154941_ok : checkTreeNode 11 72 12 [1,4,6,0,2,0,3,9,8,7] [] [] t154941 = true := by
  dsimp only [t154941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186277_ok]
  decide +kernel
def t154940 : CertTree := (.advance 6 8 t186276)
theorem t154940_ok : checkTreeNode 11 72 12 [1,4,6,0,2,0,3,9,7,8] [] [] t154940 = true := by
  dsimp only [t154940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186276_ok]
  decide +kernel
def t117368 : CertTree := (.advance 1 3 t154974)
theorem t117368_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,3,6,10,5] [] [] t117368 = true := by
  dsimp only [t117368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154974_ok]
  decide +kernel
def t117367 : CertTree := (.conflictDup 0 3 4 6)
theorem t117367_ok : checkTreeNode 11 72 11 [1,7,4,0,2,10,3,6,0,5] [] [] t117367 = true := by
  decide +kernel
def t117366 : CertTree := (.conflictDup 0 3 3 5)
theorem t117366_ok : checkTreeNode 11 72 11 [1,7,4,10,2,0,3,6,0,5] [] [] t117366 = true := by
  decide +kernel
def t117365 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117365_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,3,6,0,5] [10] [] t117365 = true := by
  decide +kernel
def t117364 : CertTree := (.advance 0 3 t154973)
theorem t117364_ok : checkTreeNode 11 72 11 [1,6,4,0,2,0,3,9,8,5] [] [] t117364 = true := by
  dsimp only [t117364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154973_ok]
  decide +kernel
def t117363 : CertTree := (.branch false t154969 [(3,t154970),(5,t154971),(7,t154972)])
theorem t117363_ok : checkTreeNode 11 72 11 [1,5,4,0,2,0,3,0,8,7] [] [] t117363 = true := by
  dsimp only [t117363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154969_ok,t154970_ok,t154971_ok,t154972_ok]
  decide +kernel
def t117362 : CertTree := (.branch false t154965 [(3,t154966),(5,t154967),(7,t154968)])
theorem t117362_ok : checkTreeNode 11 72 11 [1,5,4,0,2,0,3,0,7,8] [] [] t117362 = true := by
  dsimp only [t117362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154965_ok,t154966_ok,t154967_ok,t154968_ok]
  decide +kernel
def t117361 : CertTree := (.branch false t154962 [(2,t154963),(5,t154964)])
theorem t117361_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,3,9,7,6] [] [] t117361 = true := by
  dsimp only [t117361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154962_ok,t154963_ok,t154964_ok]
  decide +kernel
def t117360 : CertTree := (.advance 4 6 t154961)
theorem t117360_ok : checkTreeNode 11 72 11 [1,4,0,8,2,9,3,0,7,6] [] [] t117360 = true := by
  dsimp only [t117360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154961_ok]
  decide +kernel
def t117359 : CertTree := (.advance 3 5 t154960)
theorem t117359_ok : checkTreeNode 11 72 11 [1,4,0,9,2,0,3,7,8,6] [] [] t117359 = true := by
  dsimp only [t117359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154960_ok]
  decide +kernel
def t117358 : CertTree := (.branch false t154957 [(3,t154958),(5,t154959)])
theorem t117358_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,3,7,9,6] [] [] t117358 = true := by
  dsimp only [t117358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154957_ok,t154958_ok,t154959_ok]
  decide +kernel
def t117357 : CertTree := (.branch false t154954 [(2,t154955),(5,t154956)])
theorem t117357_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,3,10,8,6] [] [] t117357 = true := by
  dsimp only [t117357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154954_ok,t154955_ok,t154956_ok]
  decide +kernel
def t117356 : CertTree := (.branch false t154951 [(2,t154952),(7,t154953)])
theorem t117356_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,3,0,8,6] [] [] t117356 = true := by
  dsimp only [t117356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154951_ok,t154952_ok,t154953_ok]
  decide +kernel
def t117355 : CertTree := (.conflictDup 1 3 8 10)
theorem t117355_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,3,0,8,6] [] [] t117355 = true := by
  decide +kernel
def t117354 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117354_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,3,0,8,6] [10] [] t117354 = true := by
  decide +kernel
def t117353 : CertTree := (.branch false t154948 [(2,t154949),(5,t154950)])
theorem t117353_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,3,9,6,7] [] [] t117353 = true := by
  dsimp only [t117353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154948_ok,t154949_ok,t154950_ok]
  decide +kernel
def t117352 : CertTree := (.conflictDup 4 7 8 10)
theorem t117352_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,3,6,8,7] [] [] t117352 = true := by
  decide +kernel
def t117351 : CertTree := (.branch false t154945 [(2,t154946),(5,t154947)])
theorem t117351_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,3,6,8,7] [] [] t117351 = true := by
  dsimp only [t117351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154945_ok,t154946_ok,t154947_ok]
  decide +kernel
def t117350 : CertTree := (.conflictDup 0 3 8 10)
theorem t117350_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,3,6,8,7] [] [] t117350 = true := by
  decide +kernel
def t117349 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117349_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,3,6,8,7] [10] [] t117349 = true := by
  decide +kernel
def t117348 : CertTree := (.branch false t154942 [(3,t154943),(5,t154944)])
theorem t117348_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,3,6,10,7] [] [] t117348 = true := by
  dsimp only [t117348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154942_ok,t154943_ok,t154944_ok]
  decide +kernel
def t117347 : CertTree := (.conflictDup 0 3 5 7)
theorem t117347_ok : checkTreeNode 11 72 11 [1,4,8,0,2,10,3,6,0,7] [] [] t117347 = true := by
  decide +kernel
def t117346 : CertTree := (.conflictDup 1 3 3 5)
theorem t117346_ok : checkTreeNode 11 72 11 [1,4,8,10,2,0,3,6,0,7] [] [] t117346 = true := by
  decide +kernel
def t117345 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117345_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,3,6,0,7] [10] [] t117345 = true := by
  decide +kernel
def t117344 : CertTree := (.conflictDup 4 7 8 10)
theorem t117344_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,3,6,7,8] [] [] t117344 = true := by
  decide +kernel
def t117343 : CertTree := (.dual 10 [(1,p 0x4c931439882c518828c2)] [])
theorem t117343_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,3,6,7,8] [] [] t117343 = true := by
  decide +kernel
def t117342 : CertTree := (.conflictDup 0 3 8 10)
theorem t117342_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,3,6,7,8] [] [] t117342 = true := by
  decide +kernel
def t117341 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117341_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,3,6,7,8] [10] [] t117341 = true := by
  decide +kernel
def t117340 : CertTree := (.advance 0 3 t154941)
theorem t117340_ok : checkTreeNode 11 72 11 [1,4,6,0,2,0,3,9,8,7] [] [] t117340 = true := by
  dsimp only [t117340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154941_ok]
  decide +kernel
def t117339 : CertTree := (.advance 0 3 t154940)
theorem t117339_ok : checkTreeNode 11 72 11 [1,4,6,0,2,0,3,9,7,8] [] [] t117339 = true := by
  dsimp only [t117339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154940_ok]
  decide +kernel
def t78900 : CertTree := (.branch false t117365 [(3,t117366),(5,t117367),(8,t117368)])
theorem t78900_ok : checkTreeNode 11 72 10 [1,7,4,0,2,0,3,6,0,5] [] [] t78900 = true := by
  dsimp only [t78900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117365_ok,t117366_ok,t117367_ok,t117368_ok]
  decide +kernel
def t78899 : CertTree := (.advance 1 3 t117364)
theorem t78899_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,3,9,8,5] [] [] t78899 = true := by
  dsimp only [t78899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117364_ok]
  decide +kernel
def t78898 : CertTree := (.conflictDup 0 3 4 6)
theorem t78898_ok : checkTreeNode 11 72 10 [1,6,4,0,2,9,3,0,8,5] [] [] t78898 = true := by
  decide +kernel
def t78897 : CertTree := (.conflictDup 2 4 8 10)
theorem t78897_ok : checkTreeNode 11 72 10 [1,6,4,9,2,0,3,0,8,5] [] [] t78897 = true := by
  decide +kernel
def t78896 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78896_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,3,0,8,5] [9] [] t78896 = true := by
  decide +kernel
def t78895 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t78895_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,3,9,5,8] [] [] t78895 = true := by
  decide +kernel
def t78894 : CertTree := (.conflictDup 0 3 4 6)
theorem t78894_ok : checkTreeNode 11 72 10 [1,6,4,0,2,9,3,0,5,8] [] [] t78894 = true := by
  decide +kernel
def t78893 : CertTree := (.conflictDup 2 4 8 10)
theorem t78893_ok : checkTreeNode 11 72 10 [1,6,4,9,2,0,3,0,5,8] [] [] t78893 = true := by
  decide +kernel
def t78892 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78892_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,3,0,5,8] [9] [] t78892 = true := by
  decide +kernel
def t78891 : CertTree := (.advance 0 3 t117363)
theorem t78891_ok : checkTreeNode 11 72 10 [1,5,4,0,2,0,3,0,8,7] [] [] t78891 = true := by
  dsimp only [t78891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117363_ok]
  decide +kernel
def t78890 : CertTree := (.advance 0 3 t117362)
theorem t78890_ok : checkTreeNode 11 72 10 [1,5,4,0,2,0,3,0,7,8] [] [] t78890 = true := by
  dsimp only [t78890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117362_ok]
  decide +kernel
def t78889 : CertTree := (.conflictDup 4 6 6 8)
theorem t78889_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,3,8,7,6] [] [] t78889 = true := by
  decide +kernel
def t78888 : CertTree := (.conflictDup 3 5 6 8)
theorem t78888_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,3,8,7,6] [] [] t78888 = true := by
  decide +kernel
def t78887 : CertTree := (.conflictDup 1 3 8 10)
theorem t78887_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,3,8,7,6] [] [] t78887 = true := by
  decide +kernel
def t78886 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78886_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,3,8,7,6] [9] [] t78886 = true := by
  decide +kernel
def t78885 : CertTree := (.advance 3 5 t117361)
theorem t78885_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,3,9,7,6] [] [] t78885 = true := by
  dsimp only [t78885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117361_ok]
  decide +kernel
def t78884 : CertTree := (.advance 3 5 t117360)
theorem t78884_ok : checkTreeNode 11 72 10 [1,4,0,8,2,9,3,0,7,6] [] [] t78884 = true := by
  dsimp only [t78884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117360_ok]
  decide +kernel
def t78883 : CertTree := (.conflictDup 1 3 8 10)
theorem t78883_ok : checkTreeNode 11 72 10 [1,4,9,8,2,0,3,0,7,6] [] [] t78883 = true := by
  decide +kernel
def t78882 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t78882_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,3,0,7,6] [9] [] t78882 = true := by
  decide +kernel
def t78881 : CertTree := (.conflictDup 4 7 8 10)
theorem t78881_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,3,7,8,6] [] [] t78881 = true := by
  decide +kernel
def t78880 : CertTree := (.advance 6 8 t117359)
theorem t78880_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,3,7,8,6] [] [] t78880 = true := by
  dsimp only [t78880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117359_ok]
  decide +kernel
def t78879 : CertTree := (.conflictDup 0 3 8 10)
theorem t78879_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,3,7,8,6] [] [] t78879 = true := by
  decide +kernel
def t78878 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78878_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,3,7,8,6] [9] [] t78878 = true := by
  decide +kernel
def t78877 : CertTree := (.advance 6 8 t117358)
theorem t78877_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,3,7,9,6] [] [] t78877 = true := by
  dsimp only [t78877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117358_ok]
  decide +kernel
def t78876 : CertTree := (.conflictDup 1 3 5 7)
theorem t78876_ok : checkTreeNode 11 72 10 [1,4,8,0,2,9,3,7,0,6] [] [] t78876 = true := by
  decide +kernel
def t78875 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t78875_ok : checkTreeNode 11 72 10 [1,4,8,9,2,0,3,7,0,6] [] [] t78875 = true := by
  decide +kernel
def t78874 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78874_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,3,7,0,6] [9] [] t78874 = true := by
  decide +kernel
def t78873 : CertTree := (.branch false t117354 [(2,t117355),(5,t117356),(7,t117357)])
theorem t78873_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,3,0,8,6] [] [] t78873 = true := by
  dsimp only [t78873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117354_ok,t117355_ok,t117356_ok,t117357_ok]
  decide +kernel
def t78872 : CertTree := (.conflictDup 0 3 6 8)
theorem t78872_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,3,9,8,6] [] [] t78872 = true := by
  decide +kernel
def t78871 : CertTree := (.conflictDup 4 7 8 10)
theorem t78871_ok : checkTreeNode 11 72 10 [1,4,7,0,2,9,3,0,8,6] [] [] t78871 = true := by
  decide +kernel
def t78870 : CertTree := (.conflictDup 1 3 3 5)
theorem t78870_ok : checkTreeNode 11 72 10 [1,4,7,9,2,0,3,0,8,6] [] [] t78870 = true := by
  decide +kernel
def t78869 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78869_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,3,0,8,6] [9] [] t78869 = true := by
  decide +kernel
def t78868 : CertTree := (.conflictDup 4 7 7 9)
theorem t78868_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,3,8,6,7] [] [] t78868 = true := by
  decide +kernel
def t78867 : CertTree := (.conflictDup 3 5 6 8)
theorem t78867_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,3,8,6,7] [] [] t78867 = true := by
  decide +kernel
def t78866 : CertTree := (.conflictDup 1 3 8 10)
theorem t78866_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,3,8,6,7] [] [] t78866 = true := by
  decide +kernel
def t78865 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78865_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,3,8,6,7] [9] [] t78865 = true := by
  decide +kernel
def t78864 : CertTree := (.advance 3 5 t117353)
theorem t78864_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,3,9,6,7] [] [] t78864 = true := by
  dsimp only [t78864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117353_ok]
  decide +kernel
def t78863 : CertTree := (.dual 10005 [(667,p 0x15290714830a4144a083c718838c2),(666,p 0x4210)] [])
theorem t78863_ok : checkTreeNode 11 72 10 [1,4,0,8,2,9,3,0,6,7] [] [] t78863 = true := by
  decide +kernel
def t78862 : CertTree := (.conflictDup 1 3 8 10)
theorem t78862_ok : checkTreeNode 11 72 10 [1,4,9,8,2,0,3,0,6,7] [] [] t78862 = true := by
  decide +kernel
def t78861 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t78861_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,3,0,6,7] [9] [] t78861 = true := by
  decide +kernel
def t78860 : CertTree := (.conflictDup 4 7 8 10)
theorem t78860_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,3,7,6,8] [] [] t78860 = true := by
  decide +kernel
def t78859 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t78859_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,3,7,6,8] [] [] t78859 = true := by
  decide +kernel
def t78858 : CertTree := (.conflictDup 0 3 8 10)
theorem t78858_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,3,7,6,8] [] [] t78858 = true := by
  decide +kernel
def t78857 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78857_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,3,7,6,8] [9] [] t78857 = true := by
  decide +kernel
def t78856 : CertTree := (.conflictDup 0 3 6 8)
theorem t78856_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,3,9,6,8] [] [] t78856 = true := by
  decide +kernel
def t78855 : CertTree := (.conflictDup 4 7 8 10)
theorem t78855_ok : checkTreeNode 11 72 10 [1,4,7,0,2,9,3,0,6,8] [] [] t78855 = true := by
  decide +kernel
def t78854 : CertTree := (.conflictDup 1 3 3 5)
theorem t78854_ok : checkTreeNode 11 72 10 [1,4,7,9,2,0,3,0,6,8] [] [] t78854 = true := by
  decide +kernel
def t78853 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78853_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,3,0,6,8] [9] [] t78853 = true := by
  decide +kernel
def t78852 : CertTree := (.branch false t117349 [(2,t117350),(3,t117351),(5,t117352)])
theorem t78852_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,3,6,8,7] [] [] t78852 = true := by
  dsimp only [t78852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117349_ok,t117350_ok,t117351_ok,t117352_ok]
  decide +kernel
def t78851 : CertTree := (.branch false t117345 [(3,t117346),(5,t117347),(8,t117348)])
theorem t78851_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,3,6,0,7] [] [] t78851 = true := by
  dsimp only [t78851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117345_ok,t117346_ok,t117347_ok,t117348_ok]
  decide +kernel
def t78850 : CertTree := (.branch false t117341 [(2,t117342),(3,t117343),(5,t117344)])
theorem t78850_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,3,6,7,8] [] [] t78850 = true := by
  dsimp only [t78850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117341_ok,t117342_ok,t117343_ok,t117344_ok]
  decide +kernel
def t78849 : CertTree := (.advance 1 3 t117340)
theorem t78849_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,3,9,8,7] [] [] t78849 = true := by
  dsimp only [t78849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117340_ok]
  decide +kernel
def t78848 : CertTree := (.conflictDup 0 3 4 6)
theorem t78848_ok : checkTreeNode 11 72 10 [1,4,6,0,2,9,3,0,8,7] [] [] t78848 = true := by
  decide +kernel
def t78847 : CertTree := (.conflictDup 2 4 8 10)
theorem t78847_ok : checkTreeNode 11 72 10 [1,4,6,9,2,0,3,0,8,7] [] [] t78847 = true := by
  decide +kernel
def t78846 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78846_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,3,0,8,7] [9] [] t78846 = true := by
  decide +kernel
def t78845 : CertTree := (.advance 1 3 t117339)
theorem t78845_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,3,9,7,8] [] [] t78845 = true := by
  dsimp only [t78845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117339_ok]
  decide +kernel
def t78844 : CertTree := (.conflictDup 0 3 4 6)
theorem t78844_ok : checkTreeNode 11 72 10 [1,4,6,0,2,9,3,0,7,8] [] [] t78844 = true := by
  decide +kernel
def t78843 : CertTree := (.conflictDup 2 4 8 10)
theorem t78843_ok : checkTreeNode 11 72 10 [1,4,6,9,2,0,3,0,7,8] [] [] t78843 = true := by
  decide +kernel
def t78842 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78842_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,3,0,7,8] [9] [] t78842 = true := by
  decide +kernel
def t45464 : CertTree := (.conflictDup 6 8 8 10)
theorem t45464_ok : checkTreeNode 11 72 9 [1,0,4,0,2,7,3,8,6,5] [] [] t45464 = true := by
  decide +kernel
def t45463 : CertTree := (.conflictDup 3 5 5 7)
theorem t45463_ok : checkTreeNode 11 72 9 [1,0,4,8,2,7,3,0,6,5] [] [] t45463 = true := by
  decide +kernel
def t45462 : CertTree := (.conflictDup 1 3 4 7)
theorem t45462_ok : checkTreeNode 11 72 9 [1,8,4,0,2,7,3,0,6,5] [] [] t45462 = true := by
  decide +kernel
def t45461 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t45461_ok : checkTreeNode 11 72 9 [1,0,4,0,2,7,3,0,6,5] [8] [] t45461 = true := by
  decide +kernel
def t45460 : CertTree := (.advance 6 8 t78900)
theorem t45460_ok : checkTreeNode 11 72 9 [1,7,4,0,2,0,3,6,0,5] [] [] t45460 = true := by
  dsimp only [t45460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78900_ok]
  decide +kernel
def t45459 : CertTree := (.branch false t78896 [(3,t78897),(5,t78898),(7,t78899)])
theorem t45459_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,3,0,8,5] [] [] t45459 = true := by
  dsimp only [t45459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78896_ok,t78897_ok,t78898_ok,t78899_ok]
  decide +kernel
def t45458 : CertTree := (.conflictDup 0 3 6 8)
theorem t45458_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,3,8,0,5] [] [] t45458 = true := by
  decide +kernel
def t45457 : CertTree := (.conflictDup 0 3 5 7)
theorem t45457_ok : checkTreeNode 11 72 9 [1,6,4,0,2,8,3,0,0,5] [] [] t45457 = true := by
  decide +kernel
def t45456 : CertTree := (.conflictDup 1 3 3 5)
theorem t45456_ok : checkTreeNode 11 72 9 [1,6,4,8,2,0,3,0,0,5] [] [] t45456 = true := by
  decide +kernel
def t45455 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45455_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,3,0,0,5] [8] [] t45455 = true := by
  decide +kernel
def t45454 : CertTree := (.branch false t78892 [(3,t78893),(5,t78894),(7,t78895)])
theorem t45454_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,3,0,5,8] [] [] t45454 = true := by
  dsimp only [t45454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78892_ok,t78893_ok,t78894_ok,t78895_ok]
  decide +kernel
def t45453 : CertTree := (.conflictDup 0 3 6 8)
theorem t45453_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,3,8,5,0] [] [] t45453 = true := by
  decide +kernel
def t45452 : CertTree := (.conflictDup 0 3 5 7)
theorem t45452_ok : checkTreeNode 11 72 9 [1,6,4,0,2,8,3,0,5,0] [] [] t45452 = true := by
  decide +kernel
def t45451 : CertTree := (.conflictDup 1 3 3 5)
theorem t45451_ok : checkTreeNode 11 72 9 [1,6,4,8,2,0,3,0,5,0] [] [] t45451 = true := by
  decide +kernel
def t45450 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45450_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,3,0,5,0] [8] [] t45450 = true := by
  decide +kernel
def t45449 : CertTree := (.advance 1 3 t78891)
theorem t45449_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,3,0,8,7] [] [] t45449 = true := by
  dsimp only [t45449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78891_ok]
  decide +kernel
def t45448 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x25291a318a),(2,p 0x4a52)] [])
theorem t45448_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,3,8,0,7] [] [] t45448 = true := by
  decide +kernel
def t45447 : CertTree := (.conflictDup 0 3 4 6)
theorem t45447_ok : checkTreeNode 11 72 9 [1,5,4,0,2,8,3,0,0,7] [] [] t45447 = true := by
  decide +kernel
def t45446 : CertTree := (.conflictDup 0 3 3 5)
theorem t45446_ok : checkTreeNode 11 72 9 [1,5,4,8,2,0,3,0,0,7] [] [] t45446 = true := by
  decide +kernel
def t45445 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45445_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,3,0,0,7] [8] [] t45445 = true := by
  decide +kernel
def t45444 : CertTree := (.advance 1 3 t78890)
theorem t45444_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,3,0,7,8] [] [] t45444 = true := by
  dsimp only [t45444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78890_ok]
  decide +kernel
def t45443 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45443_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,3,8,7,0] [] [] t45443 = true := by
  decide +kernel
def t45442 : CertTree := (.conflictDup 0 3 4 6)
theorem t45442_ok : checkTreeNode 11 72 9 [1,5,4,0,2,8,3,0,7,0] [] [] t45442 = true := by
  decide +kernel
def t45441 : CertTree := (.conflictDup 0 3 3 5)
theorem t45441_ok : checkTreeNode 11 72 9 [1,5,4,8,2,0,3,0,7,0] [] [] t45441 = true := by
  decide +kernel
def t45440 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45440_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,3,0,7,0] [8] [] t45440 = true := by
  decide +kernel
def t45439 : CertTree := (.branch false t78886 [(2,t78887),(3,t78888),(5,t78889)])
theorem t45439_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,8,7,6] [] [] t45439 = true := by
  dsimp only [t45439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78886_ok,t78887_ok,t78888_ok,t78889_ok]
  decide +kernel
def t45438 : CertTree := (.conflictDup 4 7 8 10)
theorem t45438_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,3,0,7,6] [] [] t45438 = true := by
  decide +kernel
def t45437 : CertTree := (.branch false t78882 [(2,t78883),(5,t78884),(7,t78885)])
theorem t45437_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,3,0,7,6] [] [] t45437 = true := by
  dsimp only [t45437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78882_ok,t78883_ok,t78884_ok,t78885_ok]
  decide +kernel
def t45436 : CertTree := (.conflictDup 0 3 8 10)
theorem t45436_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,3,0,7,6] [] [] t45436 = true := by
  decide +kernel
def t45435 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45435_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,0,7,6] [8] [] t45435 = true := by
  decide +kernel
def t45434 : CertTree := (.branch false t78878 [(2,t78879),(3,t78880),(5,t78881)])
theorem t45434_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,7,8,6] [] [] t45434 = true := by
  dsimp only [t45434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78878_ok,t78879_ok,t78880_ok,t78881_ok]
  decide +kernel
def t45433 : CertTree := (.conflictDup 4 6 6 8)
theorem t45433_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,3,7,0,6] [] [] t45433 = true := by
  decide +kernel
def t45432 : CertTree := (.conflictDup 3 5 6 8)
theorem t45432_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,3,7,0,6] [] [] t45432 = true := by
  decide +kernel
def t45431 : CertTree := (.branch false t78874 [(3,t78875),(5,t78876),(8,t78877)])
theorem t45431_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,3,7,0,6] [] [] t45431 = true := by
  dsimp only [t45431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78874_ok,t78875_ok,t78876_ok,t78877_ok]
  decide +kernel
def t45430 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45430_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,7,0,6] [8] [] t45430 = true := by
  decide +kernel
def t45429 : CertTree := (.advance 3 5 t78873)
theorem t45429_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,3,0,8,6] [] [] t45429 = true := by
  dsimp only [t45429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78873_ok]
  decide +kernel
def t45428 : CertTree := (.dual 9999 [(370,p 0x54a4a0524e4c931441882c518828c2),(741,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t45428_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,3,8,0,6] [] [] t45428 = true := by
  decide +kernel
def t45427 : CertTree := (.dual 10001 [(513,p 0x555290714830941442083c618830c2),(128,p 0x2aa928388418420a34618830c2),(1795,p 0x54842018c6),(1154,p 0x264210)] [])
theorem t45427_ok : checkTreeNode 11 72 9 [1,4,0,7,2,8,3,0,0,6] [] [] t45427 = true := by
  decide +kernel
def t45426 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45426_ok : checkTreeNode 11 72 9 [1,4,8,7,2,0,3,0,0,6] [] [] t45426 = true := by
  decide +kernel
def t45425 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t45425_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,3,0,0,6] [8] [] t45425 = true := by
  decide +kernel
def t45424 : CertTree := (.branch false t78869 [(3,t78870),(5,t78871),(7,t78872)])
theorem t45424_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,3,0,8,6] [] [] t45424 = true := by
  dsimp only [t45424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78869_ok,t78870_ok,t78871_ok,t78872_ok]
  decide +kernel
def t45423 : CertTree := (.conflictDup 1 3 6 8)
theorem t45423_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,3,8,0,6] [] [] t45423 = true := by
  decide +kernel
def t45422 : CertTree := (.conflictDup 1 3 5 7)
theorem t45422_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,3,0,0,6] [] [] t45422 = true := by
  decide +kernel
def t45421 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45421_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,3,0,0,6] [] [] t45421 = true := by
  decide +kernel
def t45420 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45420_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,3,0,0,6] [8] [] t45420 = true := by
  decide +kernel
def t45419 : CertTree := (.branch false t78865 [(2,t78866),(3,t78867),(5,t78868)])
theorem t45419_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,8,6,7] [] [] t45419 = true := by
  dsimp only [t45419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78865_ok,t78866_ok,t78867_ok,t78868_ok]
  decide +kernel
def t45418 : CertTree := (.conflictDup 4 7 8 10)
theorem t45418_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,3,0,6,7] [] [] t45418 = true := by
  decide +kernel
def t45417 : CertTree := (.branch false t78861 [(2,t78862),(5,t78863),(7,t78864)])
theorem t45417_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,3,0,6,7] [] [] t45417 = true := by
  dsimp only [t45417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78861_ok,t78862_ok,t78863_ok,t78864_ok]
  decide +kernel
def t45416 : CertTree := (.conflictDup 0 3 8 10)
theorem t45416_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,3,0,6,7] [] [] t45416 = true := by
  decide +kernel
def t45415 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45415_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,0,6,7] [8] [] t45415 = true := by
  decide +kernel
def t45414 : CertTree := (.branch false t78857 [(2,t78858),(3,t78859),(5,t78860)])
theorem t45414_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,7,6,8] [] [] t45414 = true := by
  dsimp only [t45414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78857_ok,t78858_ok,t78859_ok,t78860_ok]
  decide +kernel
def t45413 : CertTree := (.conflictDup 4 7 7 9)
theorem t45413_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,3,7,6,0] [] [] t45413 = true := by
  decide +kernel
def t45412 : CertTree := (.conflictDup 3 5 6 8)
theorem t45412_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,3,7,6,0] [] [] t45412 = true := by
  decide +kernel
def t45411 : CertTree := (.conflictDup 0 3 7 9)
theorem t45411_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,3,7,6,0] [] [] t45411 = true := by
  decide +kernel
def t45410 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45410_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,7,6,0] [8] [] t45410 = true := by
  decide +kernel
def t45409 : CertTree := (.branch false t78853 [(3,t78854),(5,t78855),(7,t78856)])
theorem t45409_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,3,0,6,8] [] [] t45409 = true := by
  dsimp only [t45409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78853_ok,t78854_ok,t78855_ok,t78856_ok]
  decide +kernel
def t45408 : CertTree := (.conflictDup 1 3 6 8)
theorem t45408_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,3,8,6,0] [] [] t45408 = true := by
  decide +kernel
def t45407 : CertTree := (.conflictDup 1 3 5 7)
theorem t45407_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,3,0,6,0] [] [] t45407 = true := by
  decide +kernel
def t45406 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45406_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,3,0,6,0] [] [] t45406 = true := by
  decide +kernel
def t45405 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45405_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,3,0,6,0] [8] [] t45405 = true := by
  decide +kernel
def t45404 : CertTree := (.advance 6 8 t78852)
theorem t45404_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,6,8,7] [] [] t45404 = true := by
  dsimp only [t45404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78852_ok]
  decide +kernel
def t45403 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t45403_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,3,6,0,7] [] [] t45403 = true := by
  decide +kernel
def t45402 : CertTree := (.dual 9999 [(370,p 0x54a4a0524e4c931441882c518828c2),(741,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t45402_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,3,6,0,7] [] [] t45402 = true := by
  decide +kernel
def t45401 : CertTree := (.advance 6 8 t78851)
theorem t45401_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,3,6,0,7] [] [] t45401 = true := by
  dsimp only [t45401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78851_ok]
  decide +kernel
def t45400 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45400_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,6,0,7] [8] [] t45400 = true := by
  decide +kernel
def t45399 : CertTree := (.advance 6 8 t78850)
theorem t45399_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,6,7,8] [] [] t45399 = true := by
  dsimp only [t45399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78850_ok]
  decide +kernel
def t45398 : CertTree := (.conflictDup 4 7 7 9)
theorem t45398_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,3,6,7,0] [] [] t45398 = true := by
  decide +kernel
def t45397 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t45397_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,3,6,7,0] [] [] t45397 = true := by
  decide +kernel
def t45396 : CertTree := (.conflictDup 0 3 7 9)
theorem t45396_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,3,6,7,0] [] [] t45396 = true := by
  decide +kernel
def t45395 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45395_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,3,6,7,0] [8] [] t45395 = true := by
  decide +kernel
def t45394 : CertTree := (.branch false t78846 [(3,t78847),(5,t78848),(7,t78849)])
theorem t45394_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,3,0,8,7] [] [] t45394 = true := by
  dsimp only [t45394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78846_ok,t78847_ok,t78848_ok,t78849_ok]
  decide +kernel
def t45393 : CertTree := (.conflictDup 0 3 6 8)
theorem t45393_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,3,8,0,7] [] [] t45393 = true := by
  decide +kernel
def t45392 : CertTree := (.conflictDup 0 3 5 7)
theorem t45392_ok : checkTreeNode 11 72 9 [1,4,6,0,2,8,3,0,0,7] [] [] t45392 = true := by
  decide +kernel
def t45391 : CertTree := (.conflictDup 1 3 3 5)
theorem t45391_ok : checkTreeNode 11 72 9 [1,4,6,8,2,0,3,0,0,7] [] [] t45391 = true := by
  decide +kernel
def t45390 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45390_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,3,0,0,7] [8] [] t45390 = true := by
  decide +kernel
def t45389 : CertTree := (.branch false t78842 [(3,t78843),(5,t78844),(7,t78845)])
theorem t45389_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,3,0,7,8] [] [] t45389 = true := by
  dsimp only [t45389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78842_ok,t78843_ok,t78844_ok,t78845_ok]
  decide +kernel
def t45388 : CertTree := (.conflictDup 0 3 6 8)
theorem t45388_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,3,8,7,0] [] [] t45388 = true := by
  decide +kernel
def t45387 : CertTree := (.conflictDup 0 3 5 7)
theorem t45387_ok : checkTreeNode 11 72 9 [1,4,6,0,2,8,3,0,7,0] [] [] t45387 = true := by
  decide +kernel
def t45386 : CertTree := (.conflictDup 1 3 3 5)
theorem t45386_ok : checkTreeNode 11 72 9 [1,4,6,8,2,0,3,0,7,0] [] [] t45386 = true := by
  decide +kernel
def t45385 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45385_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,3,0,7,0] [8] [] t45385 = true := by
  decide +kernel
def t22422 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22422_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,3,7,6,5] [] [] t22422 = true := by
  decide +kernel
def t22421 : CertTree := (.branch false t45461 [(1,t45462),(3,t45463),(7,t45464)])
theorem t22421_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,3,0,6,5] [] [] t22421 = true := by
  dsimp only [t22421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45461_ok,t45462_ok,t45463_ok,t45464_ok]
  decide +kernel
def t22420 : CertTree := (.conflictDup 2 4 8 10)
theorem t22420_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,3,0,6,5] [] [] t22420 = true := by
  decide +kernel
def t22419 : CertTree := (.conflictDup 1 3 8 10)
theorem t22419_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,3,0,6,5] [] [] t22419 = true := by
  decide +kernel
def t22418 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22418_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,3,0,6,5] [7] [] t22418 = true := by
  decide +kernel
def t22417 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22417_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,3,6,7,5] [] [] t22417 = true := by
  decide +kernel
def t22416 : CertTree := (.conflictDup 4 6 6 8)
theorem t22416_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,3,6,0,5] [] [] t22416 = true := by
  decide +kernel
def t22415 : CertTree := (.conflictDup 3 5 6 8)
theorem t22415_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,3,6,0,5] [] [] t22415 = true := by
  decide +kernel
def t22414 : CertTree := (.advance 0 2 t45460)
theorem t22414_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,3,6,0,5] [] [] t22414 = true := by
  dsimp only [t22414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45460_ok]
  decide +kernel
def t22413 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22413_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,3,6,0,5] [7] [] t22413 = true := by
  decide +kernel
def t22412 : CertTree := (.branch false t45455 [(3,t45456),(5,t45457),(7,t45458),(8,t45459)])
theorem t22412_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,3,0,0,5] [] [] t22412 = true := by
  dsimp only [t22412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45455_ok,t45456_ok,t45457_ok,t45458_ok,t45459_ok]
  decide +kernel
def t22411 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22411_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,3,7,5,6] [] [] t22411 = true := by
  decide +kernel
def t22410 : CertTree := (.dual 10000 [(833,p 0x2a520e290614828f1c83162882),(834,p 0xe1882)] [])
theorem t22410_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,3,0,5,6] [] [] t22410 = true := by
  decide +kernel
def t22409 : CertTree := (.conflictDup 2 4 8 10)
theorem t22409_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,3,0,5,6] [] [] t22409 = true := by
  decide +kernel
def t22408 : CertTree := (.conflictDup 1 3 8 10)
theorem t22408_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,3,0,5,6] [] [] t22408 = true := by
  decide +kernel
def t22407 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22407_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,3,0,5,6] [7] [] t22407 = true := by
  decide +kernel
def t22406 : CertTree := (.branch false t45450 [(3,t45451),(5,t45452),(7,t45453),(9,t45454)])
theorem t22406_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,3,0,5,0] [] [] t22406 = true := by
  dsimp only [t22406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45450_ok,t45451_ok,t45452_ok,t45453_ok,t45454_ok]
  decide +kernel
def t22405 : CertTree := (.branch false t45445 [(3,t45446),(5,t45447),(7,t45448),(8,t45449)])
theorem t22405_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,3,0,0,7] [] [] t22405 = true := by
  dsimp only [t22405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45445_ok,t45446_ok,t45447_ok,t45448_ok,t45449_ok]
  decide +kernel
def t22404 : CertTree := (.branch false t45440 [(3,t45441),(5,t45442),(7,t45443),(9,t45444)])
theorem t22404_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,3,0,7,0] [] [] t22404 = true := by
  dsimp only [t22404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45440_ok,t45441_ok,t45442_ok,t45443_ok,t45444_ok]
  decide +kernel
def t22403 : CertTree := (.conflictDup 0 3 6 8)
theorem t22403_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,3,7,0,0] [] [] t22403 = true := by
  decide +kernel
def t22402 : CertTree := (.conflictDup 0 3 5 7)
theorem t22402_ok : checkTreeNode 11 72 8 [1,5,4,0,2,7,3,0,0,0] [] [] t22402 = true := by
  decide +kernel
def t22401 : CertTree := (.conflictDup 1 3 3 5)
theorem t22401_ok : checkTreeNode 11 72 8 [1,5,4,7,2,0,3,0,0,0] [] [] t22401 = true := by
  decide +kernel
def t22400 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t22400_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,3,0,0,0] [7] [] t22400 = true := by
  decide +kernel
def t22399 : CertTree := (.branch false t45435 [(2,t45436),(3,t45437),(5,t45438),(7,t45439)])
theorem t22399_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,0,7,6] [] [] t22399 = true := by
  dsimp only [t22399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45435_ok,t45436_ok,t45437_ok,t45438_ok,t45439_ok]
  decide +kernel
def t22398 : CertTree := (.branch false t45430 [(2,t45431),(3,t45432),(5,t45433),(8,t45434)])
theorem t22398_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,7,0,6] [] [] t22398 = true := by
  dsimp only [t22398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45430_ok,t45431_ok,t45432_ok,t45433_ok,t45434_ok]
  decide +kernel
def t22397 : CertTree := (.dual 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] [])
theorem t22397_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,3,0,0,6] [] [] t22397 = true := by
  decide +kernel
def t22396 : CertTree := (.branch false t45425 [(2,t45426),(5,t45427),(7,t45428),(8,t45429)])
theorem t22396_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,3,0,0,6] [] [] t22396 = true := by
  dsimp only [t22396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45425_ok,t45426_ok,t45427_ok,t45428_ok,t45429_ok]
  decide +kernel
def t22395 : CertTree := (.branch false t45420 [(3,t45421),(5,t45422),(7,t45423),(8,t45424)])
theorem t22395_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,3,0,0,6] [] [] t22395 = true := by
  dsimp only [t22395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45420_ok,t45421_ok,t45422_ok,t45423_ok,t45424_ok]
  decide +kernel
def t22394 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t22394_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,0,0,6] [7] [] t22394 = true := by
  decide +kernel
def t22393 : CertTree := (.branch false t45415 [(2,t45416),(3,t45417),(5,t45418),(7,t45419)])
theorem t22393_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,0,6,7] [] [] t22393 = true := by
  dsimp only [t22393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45415_ok,t45416_ok,t45417_ok,t45418_ok,t45419_ok]
  decide +kernel
def t22392 : CertTree := (.branch false t45410 [(2,t45411),(3,t45412),(5,t45413),(9,t45414)])
theorem t22392_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,7,6,0] [] [] t22392 = true := by
  dsimp only [t22392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45410_ok,t45411_ok,t45412_ok,t45413_ok,t45414_ok]
  decide +kernel
def t22391 : CertTree := (.dual 10006 [(278,p 0x1529492a520e290614829334618830c2),(278,p 0x1529492a520e250612828f34618830c2),(1111,p 0x54a524990838b1c318818c2),(5000,p 0x5294)] [])
theorem t22391_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,3,0,6,0] [] [] t22391 = true := by
  decide +kernel
def t22390 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t22390_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,3,0,6,0] [] [] t22390 = true := by
  decide +kernel
def t22389 : CertTree := (.branch false t45405 [(3,t45406),(5,t45407),(7,t45408),(9,t45409)])
theorem t22389_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,3,0,6,0] [] [] t22389 = true := by
  dsimp only [t22389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45405_ok,t45406_ok,t45407_ok,t45408_ok,t45409_ok]
  decide +kernel
def t22388 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t22388_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,0,6,0] [7] [] t22388 = true := by
  decide +kernel
def t22387 : CertTree := (.branch false t45400 [(2,t45401),(3,t45402),(5,t45403),(8,t45404)])
theorem t22387_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,6,0,7] [] [] t22387 = true := by
  dsimp only [t22387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45400_ok,t45401_ok,t45402_ok,t45403_ok,t45404_ok]
  decide +kernel
def t22386 : CertTree := (.branch false t45395 [(2,t45396),(3,t45397),(5,t45398),(9,t45399)])
theorem t22386_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,6,7,0] [] [] t22386 = true := by
  dsimp only [t22386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45395_ok,t45396_ok,t45397_ok,t45398_ok,t45399_ok]
  decide +kernel
def t22385 : CertTree := (.conflictDup 4 6 6 8)
theorem t22385_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,3,6,0,0] [] [] t22385 = true := by
  decide +kernel
def t22384 : CertTree := (.conflictDup 3 5 6 8)
theorem t22384_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,3,6,0,0] [] [] t22384 = true := by
  decide +kernel
def t22383 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t22383_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,3,6,0,0] [] [] t22383 = true := by
  decide +kernel
def t22382 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t22382_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,3,6,0,0] [7] [] t22382 = true := by
  decide +kernel
def t22381 : CertTree := (.branch false t45390 [(3,t45391),(5,t45392),(7,t45393),(8,t45394)])
theorem t22381_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,3,0,0,7] [] [] t22381 = true := by
  dsimp only [t22381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45390_ok,t45391_ok,t45392_ok,t45393_ok,t45394_ok]
  decide +kernel
def t22380 : CertTree := (.branch false t45385 [(3,t45386),(5,t45387),(7,t45388),(9,t45389)])
theorem t22380_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,3,0,7,0] [] [] t22380 = true := by
  dsimp only [t22380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45385_ok,t45386_ok,t45387_ok,t45388_ok,t45389_ok]
  decide +kernel
def t22379 : CertTree := (.conflictDup 1 3 6 8)
theorem t22379_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,3,7,0,0] [] [] t22379 = true := by
  decide +kernel
def t22378 : CertTree := (.conflictDup 1 3 5 7)
theorem t22378_ok : checkTreeNode 11 72 8 [1,4,6,0,2,7,3,0,0,0] [] [] t22378 = true := by
  decide +kernel
def t22377 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t22377_ok : checkTreeNode 11 72 8 [1,4,6,7,2,0,3,0,0,0] [] [] t22377 = true := by
  decide +kernel
def t22376 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t22376_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,3,0,0,0] [7] [] t22376 = true := by
  decide +kernel
def t8550 : CertTree := (.branch false t22418 [(1,t22419),(3,t22420),(5,t22421),(7,t22422)])
theorem t8550_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,3,0,6,5] [] [] t8550 = true := by
  dsimp only [t8550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22418_ok,t22419_ok,t22420_ok,t22421_ok,t22422_ok]
  decide +kernel
def t8549 : CertTree := (.branch false t22413 [(1,t22414),(3,t22415),(5,t22416),(8,t22417)])
theorem t8549_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,3,6,0,5] [] [] t8549 = true := by
  dsimp only [t8549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22413_ok,t22414_ok,t22415_ok,t22416_ok,t22417_ok]
  decide +kernel
def t8548 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x55121070e1882),(1428,p 0x4a52)] [])
theorem t8548_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,3,0,0,5] [] [] t8548 = true := by
  decide +kernel
def t8547 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8547_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,3,0,0,5] [] [] t8547 = true := by
  decide +kernel
def t8546 : CertTree := (.advance 0 2 t22412)
theorem t8546_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,3,0,0,5] [] [] t8546 = true := by
  dsimp only [t8546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22412_ok]
  decide +kernel
def t8545 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8545_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,3,0,0,5] [6] [] t8545 = true := by
  decide +kernel
def t8544 : CertTree := (.branch false t22407 [(1,t22408),(3,t22409),(5,t22410),(7,t22411)])
theorem t8544_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,3,0,5,6] [] [] t8544 = true := by
  dsimp only [t8544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22407_ok,t22408_ok,t22409_ok,t22410_ok,t22411_ok]
  decide +kernel
def t8543 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8543_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,3,6,5,0] [] [] t8543 = true := by
  decide +kernel
def t8542 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8542_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,3,0,5,0] [] [] t8542 = true := by
  decide +kernel
def t8541 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8541_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,3,0,5,0] [] [] t8541 = true := by
  decide +kernel
def t8540 : CertTree := (.advance 0 2 t22406)
theorem t8540_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,3,0,5,0] [] [] t8540 = true := by
  dsimp only [t8540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22406_ok]
  decide +kernel
def t8539 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t8539_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,3,0,5,0] [6] [] t8539 = true := by
  decide +kernel
def t8538 : CertTree := (.branch false t22400 [(3,t22401),(5,t22402),(7,t22403),(8,t22404),(9,t22405)])
theorem t8538_ok : checkTreeNode 11 72 7 [1,5,4,0,2,0,3,0,0,0] [] [] t8538 = true := by
  dsimp only [t8538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22400_ok,t22401_ok,t22402_ok,t22403_ok,t22404_ok,t22405_ok]
  decide +kernel
def t8537 : CertTree := (.branch false t22394 [(2,t22395),(3,t22396),(5,t22397),(7,t22398),(8,t22399)])
theorem t8537_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,3,0,0,6] [] [] t8537 = true := by
  dsimp only [t8537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22394_ok,t22395_ok,t22396_ok,t22397_ok,t22398_ok,t22399_ok]
  decide +kernel
def t8536 : CertTree := (.branch false t22388 [(2,t22389),(3,t22390),(5,t22391),(7,t22392),(9,t22393)])
theorem t8536_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,3,0,6,0] [] [] t8536 = true := by
  dsimp only [t8536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22388_ok,t22389_ok,t22390_ok,t22391_ok,t22392_ok,t22393_ok]
  decide +kernel
def t8535 : CertTree := (.branch false t22382 [(2,t22383),(3,t22384),(5,t22385),(8,t22386),(9,t22387)])
theorem t8535_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,3,6,0,0] [] [] t8535 = true := by
  dsimp only [t8535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22382_ok,t22383_ok,t22384_ok,t22385_ok,t22386_ok,t22387_ok]
  decide +kernel
def t8534 : CertTree := (.dual 9998 [(526,p 0x2aaaa520e29061482913c618830c2),(1053,p 0xaaa990838b1c318818c2),(1579,p 0x2a4a52)] [])
theorem t8534_ok : checkTreeNode 11 72 7 [1,4,0,0,2,6,3,0,0,0] [] [] t8534 = true := by
  decide +kernel
def t8533 : CertTree := (.dual 10000 [(741,p 0x2aaaa520e4c831441882c518828c2),(370,p 0x2aaaa520e44731439882c518828c2),(2593,p 0x2a4a52)] [])
theorem t8533_ok : checkTreeNode 11 72 7 [1,4,0,6,2,0,3,0,0,0] [] [] t8533 = true := by
  decide +kernel
def t8532 : CertTree := (.branch false t22376 [(3,t22377),(5,t22378),(7,t22379),(8,t22380),(9,t22381)])
theorem t8532_ok : checkTreeNode 11 72 7 [1,4,6,0,2,0,3,0,0,0] [] [] t8532 = true := by
  dsimp only [t8532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22376_ok,t22377_ok,t22378_ok,t22379_ok,t22380_ok,t22381_ok]
  decide +kernel
def t8531 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t8531_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,3,0,0,0] [6] [] t8531 = true := by
  decide +kernel
def t2526 : CertTree := (.branch false t8545 [(1,t8546),(3,t8547),(5,t8548),(7,t8549),(8,t8550)])
theorem t2526_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,3,0,0,5] [] [] t2526 = true := by
  dsimp only [t2526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8545_ok,t8546_ok,t8547_ok,t8548_ok,t8549_ok,t8550_ok]
  decide +kernel
def t2525 : CertTree := (.branch false t8539 [(1,t8540),(3,t8541),(5,t8542),(7,t8543),(9,t8544)])
theorem t2525_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,3,0,5,0] [] [] t2525 = true := by
  dsimp only [t2525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8539_ok,t8540_ok,t8541_ok,t8542_ok,t8543_ok,t8544_ok]
  decide +kernel
def t2524 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2524_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,3,5,0,0] [] [] t2524 = true := by
  decide +kernel
def t2523 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2523_ok : checkTreeNode 11 72 6 [1,0,4,0,2,5,3,0,0,0] [] [] t2523 = true := by
  decide +kernel
def t2522 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2522_ok : checkTreeNode 11 72 6 [1,0,4,5,2,0,3,0,0,0] [] [] t2522 = true := by
  decide +kernel
def t2521 : CertTree := (.advance 0 2 t8538)
theorem t2521_ok : checkTreeNode 11 72 6 [1,5,4,0,2,0,3,0,0,0] [] [] t2521 = true := by
  dsimp only [t2521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8538_ok]
  decide +kernel
def t2520 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2520_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,3,0,0,0] [5] [] t2520 = true := by
  decide +kernel
def t2519 : CertTree := (.branch false t8531 [(2,t8532),(3,t8533),(5,t8534),(7,t8535),(8,t8536),(9,t8537)])
theorem t2519_ok : checkTreeNode 11 72 6 [1,4,0,0,2,0,3,0,0,0] [] [] t2519 = true := by
  dsimp only [t2519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8531_ok,t8532_ok,t8533_ok,t8534_ok,t8535_ok,t8536_ok,t8537_ok]
  decide +kernel
def t532 : CertTree := (.branch false t2520 [(1,t2521),(3,t2522),(5,t2523),(7,t2524),(8,t2525),(9,t2526)])
theorem t532_ok : checkTreeNode 11 72 5 [1,0,4,0,2,0,3,0,0,0] [] [] t532 = true := by
  dsimp only [t532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2520_ok,t2521_ok,t2522_ok,t2523_ok,t2524_ok,t2525_ok,t2526_ok]
  decide +kernel
def t531 : CertTree := (.advance 0 2 t2519)
theorem t531_ok : checkTreeNode 11 72 5 [1,4,0,0,2,0,3,0,0,0] [] [] t531 = true := by
  dsimp only [t531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2519_ok]
  decide +kernel
def t530 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e6962882),(2,p 0xaaaa9483911cc51a5922082),(2,p 0x2aa94840f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t530_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,3,0,0,0] [4] [] t530 = true := by
  decide +kernel
end Pure11L72
