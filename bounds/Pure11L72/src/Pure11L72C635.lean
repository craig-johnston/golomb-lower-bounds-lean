import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207903 : CertTree := (.conflictDup 1 3 7 9)
theorem t207903_ok : checkTreeNode 11 72 14 [1,2,13,9,5,6,10,7,8,4] [] [] t207903 = true := by
  decide +kernel
def t207902 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t207902_ok : checkTreeNode 11 72 14 [1,2,0,9,5,6,10,7,8,4] [13] [] t207902 = true := by
  decide +kernel
def t207901 : CertTree := (.conflictDup 0 4 7 10)
theorem t207901_ok : checkTreeNode 11 72 14 [1,2,13,6,5,9,7,10,8,4] [] [] t207901 = true := by
  decide +kernel
def t207900 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t207900_ok : checkTreeNode 11 72 14 [1,2,0,6,5,9,7,10,8,4] [13] [] t207900 = true := by
  decide +kernel
def t207899 : CertTree := (.conflictDup 2 4 7 9)
theorem t207899_ok : checkTreeNode 11 72 14 [1,2,13,6,5,7,8,9,10,4] [] [] t207899 = true := by
  decide +kernel
def t207898 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207898_ok : checkTreeNode 11 72 14 [1,2,0,6,5,7,8,9,10,4] [13] [] t207898 = true := by
  decide +kernel
def t207897 : CertTree := (.conflictDup 1 4 7 10)
theorem t207897_ok : checkTreeNode 11 72 14 [1,2,6,13,5,11,12,7,10,4] [] [] t207897 = true := by
  decide +kernel
def t207896 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207896_ok : checkTreeNode 11 72 14 [1,2,6,0,5,11,12,7,10,4] [13] [] t207896 = true := by
  decide +kernel
def t207895 : CertTree := (.conflictDup 2 4 7 9)
theorem t207895_ok : checkTreeNode 11 72 14 [1,2,6,13,5,10,11,7,12,4] [] [] t207895 = true := by
  decide +kernel
def t207894 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207894_ok : checkTreeNode 11 72 14 [1,2,6,0,5,10,11,7,12,4] [13] [] t207894 = true := by
  decide +kernel
def t207893 : CertTree := (.conflictDup 1 4 7 9)
theorem t207893_ok : checkTreeNode 11 72 14 [1,2,6,13,5,12,7,11,10,4] [] [] t207893 = true := by
  decide +kernel
def t207892 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207892_ok : checkTreeNode 11 72 14 [1,2,6,0,5,12,7,11,10,4] [13] [] t207892 = true := by
  decide +kernel
def t207891 : CertTree := (.conflictDup 1 5 7 10)
theorem t207891_ok : checkTreeNode 11 72 14 [1,2,6,13,5,11,7,12,10,4] [] [] t207891 = true := by
  decide +kernel
def t207890 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207890_ok : checkTreeNode 11 72 14 [1,2,6,0,5,11,7,12,10,4] [13] [] t207890 = true := by
  decide +kernel
def t207889 : CertTree := (.conflictDup 0 5 7 10)
theorem t207889_ok : checkTreeNode 11 72 14 [1,2,6,13,5,10,7,11,12,4] [] [] t207889 = true := by
  decide +kernel
def t207888 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207888_ok : checkTreeNode 11 72 14 [1,2,6,0,5,10,7,11,12,4] [13] [] t207888 = true := by
  decide +kernel
def t184076 : CertTree := (.branch false t207902 [(2,t207903)])
theorem t184076_ok : checkTreeNode 11 72 13 [1,2,0,9,5,6,10,7,8,4] [] [] t184076 = true := by
  dsimp only [t184076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207902_ok,t207903_ok]
  decide +kernel
def t184075 : CertTree := (.conflictDup 1 3 8 10)
theorem t184075_ok : checkTreeNode 11 72 13 [1,2,12,8,5,6,9,7,10,4] [] [] t184075 = true := by
  decide +kernel
def t184074 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t184074_ok : checkTreeNode 11 72 13 [1,2,0,8,5,6,9,7,10,4] [12] [] t184074 = true := by
  decide +kernel
def t184073 : CertTree := (.branch false t207900 [(2,t207901)])
theorem t184073_ok : checkTreeNode 11 72 13 [1,2,0,6,5,9,7,10,8,4] [] [] t184073 = true := by
  dsimp only [t184073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207900_ok,t207901_ok]
  decide +kernel
def t184072 : CertTree := (.branch false t207898 [(2,t207899)])
theorem t184072_ok : checkTreeNode 11 72 13 [1,2,0,6,5,7,8,9,10,4] [] [] t184072 = true := by
  dsimp only [t184072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207898_ok,t207899_ok]
  decide +kernel
def t184071 : CertTree := (.conflictDup 4 6 7 9)
theorem t184071_ok : checkTreeNode 11 72 13 [1,2,6,0,5,12,11,7,10,4] [] [] t184071 = true := by
  decide +kernel
def t184070 : CertTree := (.conflictDup 0 4 7 10)
theorem t184070_ok : checkTreeNode 11 72 13 [1,2,6,12,5,0,11,7,10,4] [] [] t184070 = true := by
  decide +kernel
def t184069 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184069_ok : checkTreeNode 11 72 13 [1,2,6,0,5,0,11,7,10,4] [12] [] t184069 = true := by
  decide +kernel
def t184068 : CertTree := (.branch false t207896 [(3,t207897)])
theorem t184068_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,12,7,10,4] [] [] t184068 = true := by
  dsimp only [t184068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207896_ok,t207897_ok]
  decide +kernel
def t184067 : CertTree := (.conflictDup 0 4 7 10)
theorem t184067_ok : checkTreeNode 11 72 13 [1,2,6,12,5,11,0,7,10,4] [] [] t184067 = true := by
  decide +kernel
def t184066 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t184066_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,0,7,10,4] [12] [] t184066 = true := by
  decide +kernel
def t184065 : CertTree := (.conflictDup 5 7 7 10)
theorem t184065_ok : checkTreeNode 11 72 13 [1,2,6,0,5,12,10,7,11,4] [] [] t184065 = true := by
  decide +kernel
def t184064 : CertTree := (.conflictDup 2 4 7 9)
theorem t184064_ok : checkTreeNode 11 72 13 [1,2,6,12,5,0,10,7,11,4] [] [] t184064 = true := by
  decide +kernel
def t184063 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184063_ok : checkTreeNode 11 72 13 [1,2,6,0,5,0,10,7,11,4] [12] [] t184063 = true := by
  decide +kernel
def t184062 : CertTree := (.conflictDup 4 6 8 10)
theorem t184062_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,10,7,12,4] [] [] t184062 = true := by
  decide +kernel
def t184061 : CertTree := (.conflictDup 3 5 6 8)
theorem t184061_ok : checkTreeNode 11 72 13 [1,2,6,12,5,11,10,7,0,4] [] [] t184061 = true := by
  decide +kernel
def t184060 : CertTree := (.dual 1 [] [])
theorem t184060_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,10,7,0,4] [12] [] t184060 = true := by
  decide +kernel
def t184059 : CertTree := (.branch false t207894 [(3,t207895)])
theorem t184059_ok : checkTreeNode 11 72 13 [1,2,6,0,5,10,11,7,12,4] [] [] t184059 = true := by
  dsimp only [t184059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207894_ok,t207895_ok]
  decide +kernel
def t184058 : CertTree := (.conflictDup 2 4 6 8)
theorem t184058_ok : checkTreeNode 11 72 13 [1,2,6,12,5,10,11,7,0,4] [] [] t184058 = true := by
  decide +kernel
def t184057 : CertTree := (.dual 1 [] [])
theorem t184057_ok : checkTreeNode 11 72 13 [1,2,6,0,5,10,11,7,0,4] [12] [] t184057 = true := by
  decide +kernel
def t184056 : CertTree := (.branch false t207892 [(3,t207893)])
theorem t184056_ok : checkTreeNode 11 72 13 [1,2,6,0,5,12,7,11,10,4] [] [] t184056 = true := by
  dsimp only [t184056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207892_ok,t207893_ok]
  decide +kernel
def t184055 : CertTree := (.conflictDup 1 5 7 10)
theorem t184055_ok : checkTreeNode 11 72 13 [1,2,6,12,5,0,7,11,10,4] [] [] t184055 = true := by
  decide +kernel
def t184054 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184054_ok : checkTreeNode 11 72 13 [1,2,6,0,5,0,7,11,10,4] [12] [] t184054 = true := by
  decide +kernel
def t184053 : CertTree := (.branch false t207890 [(3,t207891)])
theorem t184053_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,7,12,10,4] [] [] t184053 = true := by
  dsimp only [t184053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207890_ok,t207891_ok]
  decide +kernel
def t184052 : CertTree := (.conflictDup 2 4 5 7)
theorem t184052_ok : checkTreeNode 11 72 13 [1,2,6,12,5,11,7,0,10,4] [] [] t184052 = true := by
  decide +kernel
def t184051 : CertTree := (.dual 1 [] [])
theorem t184051_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,7,0,10,4] [12] [] t184051 = true := by
  decide +kernel
def t184050 : CertTree := (.conflictDup 2 5 7 9)
theorem t184050_ok : checkTreeNode 11 72 13 [1,2,6,11,5,0,7,12,10,4] [] [] t184050 = true := by
  decide +kernel
def t184049 : CertTree := (.conflictDup 1 4 5 7)
theorem t184049_ok : checkTreeNode 11 72 13 [1,2,6,11,5,12,7,0,10,4] [] [] t184049 = true := by
  decide +kernel
def t184048 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t184048_ok : checkTreeNode 11 72 13 [1,2,6,11,5,0,7,0,10,4] [12] [] t184048 = true := by
  decide +kernel
def t184047 : CertTree := (.conflictDup 4 6 6 8)
theorem t184047_ok : checkTreeNode 11 72 13 [1,2,6,0,5,12,7,10,11,4] [] [] t184047 = true := by
  decide +kernel
def t184046 : CertTree := (.conflictDup 1 5 7 10)
theorem t184046_ok : checkTreeNode 11 72 13 [1,2,6,12,5,0,7,10,11,4] [] [] t184046 = true := by
  decide +kernel
def t184045 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184045_ok : checkTreeNode 11 72 13 [1,2,6,0,5,0,7,10,11,4] [12] [] t184045 = true := by
  decide +kernel
def t184044 : CertTree := (.conflictDup 4 6 8 10)
theorem t184044_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,7,10,12,4] [] [] t184044 = true := by
  decide +kernel
def t184043 : CertTree := (.conflictDup 3 5 6 8)
theorem t184043_ok : checkTreeNode 11 72 13 [1,2,6,12,5,11,7,10,0,4] [] [] t184043 = true := by
  decide +kernel
def t184042 : CertTree := (.dual 1 [] [])
theorem t184042_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,7,10,0,4] [12] [] t184042 = true := by
  decide +kernel
def t184041 : CertTree := (.branch false t207888 [(3,t207889)])
theorem t184041_ok : checkTreeNode 11 72 13 [1,2,6,0,5,10,7,11,12,4] [] [] t184041 = true := by
  dsimp only [t184041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207888_ok,t207889_ok]
  decide +kernel
def t184040 : CertTree := (.conflictDup 2 4 6 8)
theorem t184040_ok : checkTreeNode 11 72 13 [1,2,6,12,5,10,7,11,0,4] [] [] t184040 = true := by
  decide +kernel
def t184039 : CertTree := (.dual 1 [] [])
theorem t184039_ok : checkTreeNode 11 72 13 [1,2,6,0,5,10,7,11,0,4] [12] [] t184039 = true := by
  decide +kernel
def t151986 : CertTree := (.advance 8 10 t184076)
theorem t151986_ok : checkTreeNode 11 72 12 [1,2,0,9,5,6,10,7,8,4] [] [] t151986 = true := by
  dsimp only [t151986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184076_ok]
  decide +kernel
def t151985 : CertTree := (.branch false t184074 [(2,t184075)])
theorem t151985_ok : checkTreeNode 11 72 12 [1,2,0,8,5,6,9,7,10,4] [] [] t151985 = true := by
  dsimp only [t151985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184074_ok,t184075_ok]
  decide +kernel
def t151984 : CertTree := (.advance 8 10 t184073)
theorem t151984_ok : checkTreeNode 11 72 12 [1,2,0,6,5,9,7,10,8,4] [] [] t151984 = true := by
  dsimp only [t151984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184073_ok]
  decide +kernel
def t151983 : CertTree := (.advance 4 6 t184072)
theorem t151983_ok : checkTreeNode 11 72 12 [1,2,0,6,5,7,8,9,10,4] [] [] t151983 = true := by
  dsimp only [t151983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184072_ok]
  decide +kernel
def t151982 : CertTree := (.branch false t184069 [(3,t184070),(5,t184071)])
theorem t151982_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,11,7,10,4] [] [] t151982 = true := by
  dsimp only [t151982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184069_ok,t184070_ok,t184071_ok]
  decide +kernel
def t151981 : CertTree := (.branch false t184066 [(3,t184067),(6,t184068)])
theorem t151981_ok : checkTreeNode 11 72 12 [1,2,6,0,5,11,0,7,10,4] [] [] t151981 = true := by
  dsimp only [t151981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184066_ok,t184067_ok,t184068_ok]
  decide +kernel
def t151980 : CertTree := (.conflictDup 2 4 7 9)
theorem t151980_ok : checkTreeNode 11 72 12 [1,2,6,11,5,0,0,7,10,4] [] [] t151980 = true := by
  decide +kernel
def t151979 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t151979_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,0,7,10,4] [11] [] t151979 = true := by
  decide +kernel
def t151978 : CertTree := (.branch false t184063 [(3,t184064),(5,t184065)])
theorem t151978_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,10,7,11,4] [] [] t151978 = true := by
  dsimp only [t151978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184063_ok,t184064_ok,t184065_ok]
  decide +kernel
def t151977 : CertTree := (.branch false t184060 [(3,t184061),(8,t184062)])
theorem t151977_ok : checkTreeNode 11 72 12 [1,2,6,0,5,11,10,7,0,4] [] [] t151977 = true := by
  dsimp only [t151977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184060_ok,t184061_ok,t184062_ok]
  decide +kernel
def t151976 : CertTree := (.conflictDup 2 4 6 8)
theorem t151976_ok : checkTreeNode 11 72 12 [1,2,6,11,5,0,10,7,0,4] [] [] t151976 = true := by
  decide +kernel
def t151975 : CertTree := (.dual 10002 [(1667,p 0x54a4a04a4e44631458a41842082102),(833,p 0x4c94a0318c)] [])
theorem t151975_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,10,7,0,4] [11] [] t151975 = true := by
  decide +kernel
def t151974 : CertTree := (.conflictDup 4 6 8 10)
theorem t151974_ok : checkTreeNode 11 72 12 [1,2,6,0,5,10,0,7,11,4] [] [] t151974 = true := by
  decide +kernel
def t151973 : CertTree := (.branch false t184057 [(3,t184058),(8,t184059)])
theorem t151973_ok : checkTreeNode 11 72 12 [1,2,6,0,5,10,11,7,0,4] [] [] t151973 = true := by
  dsimp only [t151973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184057_ok,t184058_ok,t184059_ok]
  decide +kernel
def t151972 : CertTree := (.dual 4 [(1,p 0x2a525044739839ca)] [])
theorem t151972_ok : checkTreeNode 11 72 12 [1,2,6,11,5,10,0,7,0,4] [] [] t151972 = true := by
  decide +kernel
def t151971 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t151971_ok : checkTreeNode 11 72 12 [1,2,6,0,5,10,0,7,0,4] [11] [] t151971 = true := by
  decide +kernel
def t151970 : CertTree := (.branch false t184054 [(3,t184055),(5,t184056)])
theorem t151970_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,7,11,10,4] [] [] t151970 = true := by
  dsimp only [t151970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184054_ok,t184055_ok,t184056_ok]
  decide +kernel
def t151969 : CertTree := (.branch false t184051 [(3,t184052),(7,t184053)])
theorem t151969_ok : checkTreeNode 11 72 12 [1,2,6,0,5,11,7,0,10,4] [] [] t151969 = true := by
  dsimp only [t151969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184051_ok,t184052_ok,t184053_ok]
  decide +kernel
def t151968 : CertTree := (.branch false t184048 [(5,t184049),(7,t184050)])
theorem t151968_ok : checkTreeNode 11 72 12 [1,2,6,11,5,0,7,0,10,4] [] [] t151968 = true := by
  dsimp only [t151968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184048_ok,t184049_ok,t184050_ok]
  decide +kernel
def t151967 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t151967_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,7,0,10,4] [11] [] t151967 = true := by
  decide +kernel
def t151966 : CertTree := (.branch false t184045 [(3,t184046),(5,t184047)])
theorem t151966_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,7,10,11,4] [] [] t151966 = true := by
  dsimp only [t151966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184045_ok,t184046_ok,t184047_ok]
  decide +kernel
def t151965 : CertTree := (.branch false t184042 [(3,t184043),(8,t184044)])
theorem t151965_ok : checkTreeNode 11 72 12 [1,2,6,0,5,11,7,10,0,4] [] [] t151965 = true := by
  dsimp only [t151965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184042_ok,t184043_ok,t184044_ok]
  decide +kernel
def t151964 : CertTree := (.conflictDup 2 4 6 8)
theorem t151964_ok : checkTreeNode 11 72 12 [1,2,6,11,5,0,7,10,0,4] [] [] t151964 = true := by
  decide +kernel
def t151963 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t151963_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,7,10,0,4] [11] [] t151963 = true := by
  decide +kernel
def t151962 : CertTree := (.conflictDup 4 6 8 10)
theorem t151962_ok : checkTreeNode 11 72 12 [1,2,6,0,5,10,7,0,11,4] [] [] t151962 = true := by
  decide +kernel
def t151961 : CertTree := (.branch false t184039 [(3,t184040),(8,t184041)])
theorem t151961_ok : checkTreeNode 11 72 12 [1,2,6,0,5,10,7,11,0,4] [] [] t151961 = true := by
  dsimp only [t151961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184039_ok,t184040_ok,t184041_ok]
  decide +kernel
def t151960 : CertTree := (.conflictDup 2 4 5 7)
theorem t151960_ok : checkTreeNode 11 72 12 [1,2,6,11,5,10,7,0,0,4] [] [] t151960 = true := by
  decide +kernel
def t151959 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t151959_ok : checkTreeNode 11 72 12 [1,2,6,0,5,10,7,0,0,4] [11] [] t151959 = true := by
  decide +kernel
def t113829 : CertTree := (.advance 4 6 t151986)
theorem t113829_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,10,7,8,4] [] [] t113829 = true := by
  dsimp only [t113829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151986_ok]
  decide +kernel
def t113828 : CertTree := (.conflictDup 1 3 8 10)
theorem t113828_ok : checkTreeNode 11 72 11 [1,2,10,9,5,6,0,7,8,4] [] [] t113828 = true := by
  decide +kernel
def t113827 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t113827_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,0,7,8,4] [10] [] t113827 = true := by
  decide +kernel
def t113826 : CertTree := (.conflictDup 3 5 6 8)
theorem t113826_ok : checkTreeNode 11 72 11 [1,2,0,10,5,6,8,7,9,4] [] [] t113826 = true := by
  decide +kernel
def t113825 : CertTree := (.conflictDup 0 3 8 10)
theorem t113825_ok : checkTreeNode 11 72 11 [1,2,10,0,5,6,8,7,9,4] [] [] t113825 = true := by
  decide +kernel
def t113824 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113824_ok : checkTreeNode 11 72 11 [1,2,0,0,5,6,8,7,9,4] [10] [] t113824 = true := by
  decide +kernel
def t113823 : CertTree := (.advance 4 6 t151985)
theorem t113823_ok : checkTreeNode 11 72 11 [1,2,0,8,5,6,9,7,10,4] [] [] t113823 = true := by
  dsimp only [t113823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151985_ok]
  decide +kernel
def t113822 : CertTree := (.conflictDup 1 4 4 7)
theorem t113822_ok : checkTreeNode 11 72 11 [1,2,10,8,5,6,9,7,0,4] [] [] t113822 = true := by
  decide +kernel
def t113821 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113821_ok : checkTreeNode 11 72 11 [1,2,0,8,5,6,9,7,0,4] [10] [] t113821 = true := by
  decide +kernel
def t113820 : CertTree := (.conflictDup 3 6 7 10)
theorem t113820_ok : checkTreeNode 11 72 11 [1,2,0,10,5,6,7,9,8,4] [] [] t113820 = true := by
  decide +kernel
def t113819 : CertTree := (.conflictDup 1 3 8 10)
theorem t113819_ok : checkTreeNode 11 72 11 [1,2,10,0,5,6,7,9,8,4] [] [] t113819 = true := by
  decide +kernel
def t113818 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113818_ok : checkTreeNode 11 72 11 [1,2,0,0,5,6,7,9,8,4] [10] [] t113818 = true := by
  decide +kernel
def t113817 : CertTree := (.conflictDup 4 7 7 9)
theorem t113817_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,7,10,8,4] [] [] t113817 = true := by
  decide +kernel
def t113816 : CertTree := (.conflictDup 1 3 8 10)
theorem t113816_ok : checkTreeNode 11 72 11 [1,2,10,9,5,6,7,0,8,4] [] [] t113816 = true := by
  decide +kernel
def t113815 : CertTree := (.dual 10000 [(1667,p 0x2a420e1c318818c2),(1666,p 0x4a101c318818c2)] [])
theorem t113815_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,7,0,8,4] [10] [] t113815 = true := by
  decide +kernel
def t113814 : CertTree := (.conflictDup 3 5 8 10)
theorem t113814_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,7,8,10,4] [] [] t113814 = true := by
  decide +kernel
def t113813 : CertTree := (.conflictDup 1 4 5 8)
theorem t113813_ok : checkTreeNode 11 72 11 [1,2,10,9,5,6,7,8,0,4] [] [] t113813 = true := by
  decide +kernel
def t113812 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113812_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,7,8,0,4] [10] [] t113812 = true := by
  decide +kernel
def t113811 : CertTree := (.conflictDup 4 7 7 10)
theorem t113811_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,10,8,9,4] [] [] t113811 = true := by
  decide +kernel
def t113810 : CertTree := (.conflictDup 0 3 8 10)
theorem t113810_ok : checkTreeNode 11 72 11 [1,2,10,7,5,6,0,8,9,4] [] [] t113810 = true := by
  decide +kernel
def t113809 : CertTree := (.dual 9997 [(833,p 0xa90730839441c834618830c2),(1667,p 0x39ce)] [])
theorem t113809_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,0,8,9,4] [10] [] t113809 = true := by
  decide +kernel
def t113808 : CertTree := (.conflictDup 3 6 7 9)
theorem t113808_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,9,8,10,4] [] [] t113808 = true := by
  decide +kernel
def t113807 : CertTree := (.conflictDup 2 4 6 8)
theorem t113807_ok : checkTreeNode 11 72 11 [1,2,10,7,5,6,9,8,0,4] [] [] t113807 = true := by
  decide +kernel
def t113806 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113806_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,9,8,0,4] [10] [] t113806 = true := by
  decide +kernel
def t113805 : CertTree := (.conflictDup 4 7 7 9)
theorem t113805_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,8,10,9,4] [] [] t113805 = true := by
  decide +kernel
def t113804 : CertTree := (.conflictDup 0 3 8 10)
theorem t113804_ok : checkTreeNode 11 72 11 [1,2,10,7,5,6,8,0,9,4] [] [] t113804 = true := by
  decide +kernel
def t113803 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t113803_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,8,0,9,4] [10] [] t113803 = true := by
  decide +kernel
def t113802 : CertTree := (.conflictDup 5 7 8 10)
theorem t113802_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,8,9,10,4] [] [] t113802 = true := by
  decide +kernel
def t113801 : CertTree := (.conflictDup 2 4 6 8)
theorem t113801_ok : checkTreeNode 11 72 11 [1,2,10,7,5,6,8,9,0,4] [] [] t113801 = true := by
  decide +kernel
def t113800 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113800_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,8,9,0,4] [10] [] t113800 = true := by
  decide +kernel
def t113799 : CertTree := (.conflictDup 5 7 7 10)
theorem t113799_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,9,7,8,4] [] [] t113799 = true := by
  decide +kernel
def t113798 : CertTree := (.conflictDup 1 3 8 10)
theorem t113798_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,9,7,8,4] [] [] t113798 = true := by
  decide +kernel
def t113797 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113797_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,9,7,8,4] [10] [] t113797 = true := by
  decide +kernel
def t113796 : CertTree := (.conflictDup 5 7 7 10)
theorem t113796_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,10,7,8,4] [] [] t113796 = true := by
  decide +kernel
def t113795 : CertTree := (.conflictDup 1 3 8 10)
theorem t113795_ok : checkTreeNode 11 72 11 [1,2,10,6,5,9,0,7,8,4] [] [] t113795 = true := by
  decide +kernel
def t113794 : CertTree := (.dual 9 [(1,p 0xa90730739439c82c518828c2),(1,p 0x39ce)] [])
theorem t113794_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,0,7,8,4] [10] [] t113794 = true := by
  decide +kernel
def t113793 : CertTree := (.conflictDup 4 6 6 8)
theorem t113793_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,8,7,9,4] [] [] t113793 = true := by
  decide +kernel
def t113792 : CertTree := (.conflictDup 0 3 8 10)
theorem t113792_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,8,7,9,4] [] [] t113792 = true := by
  decide +kernel
def t113791 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113791_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,8,7,9,4] [10] [] t113791 = true := by
  decide +kernel
def t113790 : CertTree := (.conflictDup 4 6 8 10)
theorem t113790_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,8,7,10,4] [] [] t113790 = true := by
  decide +kernel
def t113789 : CertTree := (.conflictDup 0 5 5 8)
theorem t113789_ok : checkTreeNode 11 72 11 [1,2,10,6,5,9,8,7,0,4] [] [] t113789 = true := by
  decide +kernel
def t113788 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113788_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,8,7,0,4] [10] [] t113788 = true := by
  decide +kernel
def t113787 : CertTree := (.conflictDup 5 7 7 9)
theorem t113787_ok : checkTreeNode 11 72 11 [1,2,0,6,5,8,9,7,10,4] [] [] t113787 = true := by
  decide +kernel
def t113786 : CertTree := (.conflictDup 2 4 6 8)
theorem t113786_ok : checkTreeNode 11 72 11 [1,2,10,6,5,8,9,7,0,4] [] [] t113786 = true := by
  decide +kernel
def t113785 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113785_ok : checkTreeNode 11 72 11 [1,2,0,6,5,8,9,7,0,4] [10] [] t113785 = true := by
  decide +kernel
def t113784 : CertTree := (.conflictDup 3 6 7 10)
theorem t113784_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,7,9,8,4] [] [] t113784 = true := by
  decide +kernel
def t113783 : CertTree := (.conflictDup 1 3 8 10)
theorem t113783_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,7,9,8,4] [] [] t113783 = true := by
  decide +kernel
def t113782 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113782_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,7,9,8,4] [10] [] t113782 = true := by
  decide +kernel
def t113781 : CertTree := (.advance 3 5 t151984)
theorem t113781_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,7,10,8,4] [] [] t113781 = true := by
  dsimp only [t113781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151984_ok]
  decide +kernel
def t113780 : CertTree := (.conflictDup 1 3 8 10)
theorem t113780_ok : checkTreeNode 11 72 11 [1,2,10,6,5,9,7,0,8,4] [] [] t113780 = true := by
  decide +kernel
def t113779 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113779_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,7,0,8,4] [10] [] t113779 = true := by
  decide +kernel
def t113778 : CertTree := (.conflictDup 3 6 7 10)
theorem t113778_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,7,8,9,4] [] [] t113778 = true := by
  decide +kernel
def t113777 : CertTree := (.conflictDup 0 3 8 10)
theorem t113777_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,7,8,9,4] [] [] t113777 = true := by
  decide +kernel
def t113776 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t113776_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,7,8,9,4] [10] [] t113776 = true := by
  decide +kernel
def t113775 : CertTree := (.conflictDup 4 6 8 10)
theorem t113775_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,7,8,10,4] [] [] t113775 = true := by
  decide +kernel
def t113774 : CertTree := (.conflictDup 0 5 5 8)
theorem t113774_ok : checkTreeNode 11 72 11 [1,2,10,6,5,9,7,8,0,4] [] [] t113774 = true := by
  decide +kernel
def t113773 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113773_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,7,8,0,4] [10] [] t113773 = true := by
  decide +kernel
def t113772 : CertTree := (.conflictDup 3 6 7 9)
theorem t113772_ok : checkTreeNode 11 72 11 [1,2,0,6,5,8,7,9,10,4] [] [] t113772 = true := by
  decide +kernel
def t113771 : CertTree := (.conflictDup 2 4 6 8)
theorem t113771_ok : checkTreeNode 11 72 11 [1,2,10,6,5,8,7,9,0,4] [] [] t113771 = true := by
  decide +kernel
def t113770 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113770_ok : checkTreeNode 11 72 11 [1,2,0,6,5,8,7,9,0,4] [10] [] t113770 = true := by
  decide +kernel
def t113769 : CertTree := (.conflictDup 5 7 7 9)
theorem t113769_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,10,8,9,4] [] [] t113769 = true := by
  decide +kernel
def t113768 : CertTree := (.conflictDup 0 3 8 10)
theorem t113768_ok : checkTreeNode 11 72 11 [1,2,10,6,5,7,0,8,9,4] [] [] t113768 = true := by
  decide +kernel
def t113767 : CertTree := (.dual 10000 [(1111,p 0x44739839ca2c518828c2),(5556,p 0x39ce)] [])
theorem t113767_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,0,8,9,4] [10] [] t113767 = true := by
  decide +kernel
def t113766 : CertTree := (.conflictDup 3 6 7 9)
theorem t113766_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,9,8,10,4] [] [] t113766 = true := by
  decide +kernel
def t113765 : CertTree := (.conflictDup 0 5 5 8)
theorem t113765_ok : checkTreeNode 11 72 11 [1,2,10,6,5,7,9,8,0,4] [] [] t113765 = true := by
  decide +kernel
def t113764 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113764_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,9,8,0,4] [10] [] t113764 = true := by
  decide +kernel
def t113763 : CertTree := (.conflictDup 3 6 6 8)
theorem t113763_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,8,10,9,4] [] [] t113763 = true := by
  decide +kernel
def t113762 : CertTree := (.conflictDup 0 3 8 10)
theorem t113762_ok : checkTreeNode 11 72 11 [1,2,10,6,5,7,8,0,9,4] [] [] t113762 = true := by
  decide +kernel
def t113761 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113761_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,8,0,9,4] [10] [] t113761 = true := by
  decide +kernel
def t113760 : CertTree := (.advance 3 5 t151983)
theorem t113760_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,8,9,10,4] [] [] t113760 = true := by
  dsimp only [t113760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151983_ok]
  decide +kernel
def t113759 : CertTree := (.conflictDup 0 5 5 8)
theorem t113759_ok : checkTreeNode 11 72 11 [1,2,10,6,5,7,8,9,0,4] [] [] t113759 = true := by
  decide +kernel
def t113758 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113758_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,8,9,0,4] [10] [] t113758 = true := by
  decide +kernel
def t113757 : CertTree := (.branch false t151979 [(3,t151980),(5,t151981),(6,t151982)])
theorem t113757_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,0,7,10,4] [] [] t113757 = true := by
  dsimp only [t113757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151979_ok,t151980_ok,t151981_ok,t151982_ok]
  decide +kernel
def t113756 : CertTree := (.branch false t151975 [(3,t151976),(5,t151977),(8,t151978)])
theorem t113756_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,10,7,0,4] [] [] t113756 = true := by
  dsimp only [t113756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151975_ok,t151976_ok,t151977_ok,t151978_ok]
  decide +kernel
def t113755 : CertTree := (.branch false t151971 [(3,t151972),(6,t151973),(8,t151974)])
theorem t113755_ok : checkTreeNode 11 72 11 [1,2,6,0,5,10,0,7,0,4] [] [] t113755 = true := by
  dsimp only [t113755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151971_ok,t151972_ok,t151973_ok,t151974_ok]
  decide +kernel
def t113754 : CertTree := (.dual 5 [(1,p 0xa9494134463143188)] [])
theorem t113754_ok : checkTreeNode 11 72 11 [1,2,6,10,5,0,0,7,0,4] [] [] t113754 = true := by
  decide +kernel
def t113753 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t113753_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,0,7,0,4] [10] [] t113753 = true := by
  decide +kernel
def t113752 : CertTree := (.branch false t151967 [(3,t151968),(5,t151969),(7,t151970)])
theorem t113752_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,7,0,10,4] [] [] t113752 = true := by
  dsimp only [t113752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151967_ok,t151968_ok,t151969_ok,t151970_ok]
  decide +kernel
def t113751 : CertTree := (.branch false t151963 [(3,t151964),(5,t151965),(8,t151966)])
theorem t113751_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,7,10,0,4] [] [] t113751 = true := by
  dsimp only [t113751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151963_ok,t151964_ok,t151965_ok,t151966_ok]
  decide +kernel
def t113750 : CertTree := (.branch false t151959 [(3,t151960),(7,t151961),(8,t151962)])
theorem t113750_ok : checkTreeNode 11 72 11 [1,2,6,0,5,10,7,0,0,4] [] [] t113750 = true := by
  dsimp only [t113750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151959_ok,t151960_ok,t151961_ok,t151962_ok]
  decide +kernel
def t113749 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t113749_ok : checkTreeNode 11 72 11 [1,2,6,10,5,0,7,0,0,4] [] [] t113749 = true := by
  decide +kernel
def t113748 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t113748_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,7,0,0,4] [10] [] t113748 = true := by
  decide +kernel
def t74857 : CertTree := (.conflictDup 5 7 7 9)
theorem t74857_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,9,7,8,4] [] [] t74857 = true := by
  decide +kernel
def t74856 : CertTree := (.branch false t113827 [(2,t113828),(6,t113829)])
theorem t74856_ok : checkTreeNode 11 72 10 [1,2,0,9,5,6,0,7,8,4] [] [] t74856 = true := by
  dsimp only [t74856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113827_ok,t113828_ok,t113829_ok]
  decide +kernel
def t74855 : CertTree := (.conflictDup 0 3 8 10)
theorem t74855_ok : checkTreeNode 11 72 10 [1,2,9,0,5,6,0,7,8,4] [] [] t74855 = true := by
  decide +kernel
def t74854 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t74854_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,0,7,8,4] [9] [] t74854 = true := by
  decide +kernel
def t74853 : CertTree := (.branch false t113824 [(2,t113825),(3,t113826)])
theorem t74853_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,8,7,9,4] [] [] t74853 = true := by
  dsimp only [t74853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113824_ok,t113825_ok,t113826_ok]
  decide +kernel
def t74852 : CertTree := (.conflictDup 3 5 5 7)
theorem t74852_ok : checkTreeNode 11 72 10 [1,2,0,9,5,6,8,7,0,4] [] [] t74852 = true := by
  decide +kernel
def t74851 : CertTree := (.conflictDup 1 3 4 6)
theorem t74851_ok : checkTreeNode 11 72 10 [1,2,9,0,5,6,8,7,0,4] [] [] t74851 = true := by
  decide +kernel
def t74850 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t74850_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,8,7,0,4] [9] [] t74850 = true := by
  decide +kernel
def t74849 : CertTree := (.conflictDup 3 5 8 10)
theorem t74849_ok : checkTreeNode 11 72 10 [1,2,0,8,5,6,0,7,9,4] [] [] t74849 = true := by
  decide +kernel
def t74848 : CertTree := (.branch false t113821 [(2,t113822),(8,t113823)])
theorem t74848_ok : checkTreeNode 11 72 10 [1,2,0,8,5,6,9,7,0,4] [] [] t74848 = true := by
  dsimp only [t74848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113821_ok,t113822_ok,t113823_ok]
  decide +kernel
def t74847 : CertTree := (.conflictDup 1 3 4 6)
theorem t74847_ok : checkTreeNode 11 72 10 [1,2,9,8,5,6,0,7,0,4] [] [] t74847 = true := by
  decide +kernel
def t74846 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74846_ok : checkTreeNode 11 72 10 [1,2,0,8,5,6,0,7,0,4] [9] [] t74846 = true := by
  decide +kernel
def t74845 : CertTree := (.branch false t113818 [(2,t113819),(3,t113820)])
theorem t74845_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,7,9,8,4] [] [] t74845 = true := by
  dsimp only [t74845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113818_ok,t113819_ok,t113820_ok]
  decide +kernel
def t74844 : CertTree := (.branch false t113815 [(2,t113816),(7,t113817)])
theorem t74844_ok : checkTreeNode 11 72 10 [1,2,0,9,5,6,7,0,8,4] [] [] t74844 = true := by
  dsimp only [t74844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113815_ok,t113816_ok,t113817_ok]
  decide +kernel
def t74843 : CertTree := (.conflictDup 0 3 8 10)
theorem t74843_ok : checkTreeNode 11 72 10 [1,2,9,0,5,6,7,0,8,4] [] [] t74843 = true := by
  decide +kernel
def t74842 : CertTree := (.dual 9999 [(294,p 0x2a520e29061482913c718830c2),(294,p 0x2a520e290614828f34618828c2),(883,p 0x990838b1c318818c2)] [])
theorem t74842_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,7,0,8,4] [9] [] t74842 = true := by
  decide +kernel
def t74841 : CertTree := (.conflictDup 5 7 8 10)
theorem t74841_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,7,8,9,4] [] [] t74841 = true := by
  decide +kernel
def t74840 : CertTree := (.branch false t113812 [(2,t113813),(8,t113814)])
theorem t74840_ok : checkTreeNode 11 72 10 [1,2,0,9,5,6,7,8,0,4] [] [] t74840 = true := by
  dsimp only [t74840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113812_ok,t113813_ok,t113814_ok]
  decide +kernel
def t74839 : CertTree := (.conflictDup 1 3 4 6)
theorem t74839_ok : checkTreeNode 11 72 10 [1,2,9,0,5,6,7,8,0,4] [] [] t74839 = true := by
  decide +kernel
def t74838 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t74838_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,7,8,0,4] [9] [] t74838 = true := by
  decide +kernel
def t74837 : CertTree := (.branch false t113809 [(2,t113810),(6,t113811)])
theorem t74837_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,0,8,9,4] [] [] t74837 = true := by
  dsimp only [t74837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113809_ok,t113810_ok,t113811_ok]
  decide +kernel
def t74836 : CertTree := (.branch false t113806 [(2,t113807),(8,t113808)])
theorem t74836_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,9,8,0,4] [] [] t74836 = true := by
  dsimp only [t74836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113806_ok,t113807_ok,t113808_ok]
  decide +kernel
def t74835 : CertTree := (.conflictDup 1 3 4 6)
theorem t74835_ok : checkTreeNode 11 72 10 [1,2,9,7,5,6,0,8,0,4] [] [] t74835 = true := by
  decide +kernel
def t74834 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74834_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,0,8,0,4] [9] [] t74834 = true := by
  decide +kernel
def t74833 : CertTree := (.branch false t113803 [(2,t113804),(7,t113805)])
theorem t74833_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,8,0,9,4] [] [] t74833 = true := by
  dsimp only [t74833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113803_ok,t113804_ok,t113805_ok]
  decide +kernel
def t74832 : CertTree := (.branch false t113800 [(2,t113801),(8,t113802)])
theorem t74832_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,8,9,0,4] [] [] t74832 = true := by
  dsimp only [t74832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113800_ok,t113801_ok,t113802_ok]
  decide +kernel
def t74831 : CertTree := (.conflictDup 0 4 4 7)
theorem t74831_ok : checkTreeNode 11 72 10 [1,2,9,7,5,6,8,0,0,4] [] [] t74831 = true := by
  decide +kernel
def t74830 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t74830_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,8,0,0,4] [9] [] t74830 = true := by
  decide +kernel
def t74829 : CertTree := (.branch false t113797 [(2,t113798),(5,t113799)])
theorem t74829_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,9,7,8,4] [] [] t74829 = true := by
  dsimp only [t74829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113797_ok,t113798_ok,t113799_ok]
  decide +kernel
def t74828 : CertTree := (.branch false t113794 [(2,t113795),(6,t113796)])
theorem t74828_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,0,7,8,4] [] [] t74828 = true := by
  dsimp only [t74828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113794_ok,t113795_ok,t113796_ok]
  decide +kernel
def t74827 : CertTree := (.conflictDup 0 3 8 10)
theorem t74827_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,0,7,8,4] [] [] t74827 = true := by
  decide +kernel
def t74826 : CertTree := (.dual 16 [(1,p 0x1544731431882c518828c2),(1,p 0x113c631431882c418820c2),(6,p 0x1e318c)] [])
theorem t74826_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,0,7,8,4] [9] [] t74826 = true := by
  decide +kernel
def t74825 : CertTree := (.branch false t113791 [(2,t113792),(5,t113793)])
theorem t74825_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,8,7,9,4] [] [] t74825 = true := by
  dsimp only [t74825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113791_ok,t113792_ok,t113793_ok]
  decide +kernel
def t74824 : CertTree := (.branch false t113788 [(2,t113789),(8,t113790)])
theorem t74824_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,8,7,0,4] [] [] t74824 = true := by
  dsimp only [t74824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113788_ok,t113789_ok,t113790_ok]
  decide +kernel
def t74823 : CertTree := (.conflictDup 2 4 6 8)
theorem t74823_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,8,7,0,4] [] [] t74823 = true := by
  decide +kernel
def t74822 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t74822_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,8,7,0,4] [9] [] t74822 = true := by
  decide +kernel
def t74821 : CertTree := (.conflictDup 4 6 8 10)
theorem t74821_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,0,7,9,4] [] [] t74821 = true := by
  decide +kernel
def t74820 : CertTree := (.branch false t113785 [(2,t113786),(8,t113787)])
theorem t74820_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,9,7,0,4] [] [] t74820 = true := by
  dsimp only [t74820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113785_ok,t113786_ok,t113787_ok]
  decide +kernel
def t74819 : CertTree := (.conflictDup 1 3 3 5)
theorem t74819_ok : checkTreeNode 11 72 10 [1,2,9,6,5,8,0,7,0,4] [] [] t74819 = true := by
  decide +kernel
def t74818 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74818_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,0,7,0,4] [9] [] t74818 = true := by
  decide +kernel
def t74817 : CertTree := (.branch false t113782 [(2,t113783),(5,t113784)])
theorem t74817_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,9,8,4] [] [] t74817 = true := by
  dsimp only [t74817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113782_ok,t113783_ok,t113784_ok]
  decide +kernel
def t74816 : CertTree := (.branch false t113779 [(2,t113780),(7,t113781)])
theorem t74816_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,7,0,8,4] [] [] t74816 = true := by
  dsimp only [t74816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113779_ok,t113780_ok,t113781_ok]
  decide +kernel
def t74815 : CertTree := (.conflictDup 0 3 8 10)
theorem t74815_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,7,0,8,4] [] [] t74815 = true := by
  decide +kernel
def t74814 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t74814_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,0,8,4] [9] [] t74814 = true := by
  decide +kernel
def t74813 : CertTree := (.branch false t113776 [(2,t113777),(5,t113778)])
theorem t74813_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,8,9,4] [] [] t74813 = true := by
  dsimp only [t74813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113776_ok,t113777_ok,t113778_ok]
  decide +kernel
def t74812 : CertTree := (.branch false t113773 [(2,t113774),(8,t113775)])
theorem t74812_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,7,8,0,4] [] [] t74812 = true := by
  dsimp only [t74812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113773_ok,t113774_ok,t113775_ok]
  decide +kernel
def t74811 : CertTree := (.conflictDup 2 4 6 8)
theorem t74811_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,7,8,0,4] [] [] t74811 = true := by
  decide +kernel
def t74810 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t74810_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,8,0,4] [9] [] t74810 = true := by
  decide +kernel
def t74809 : CertTree := (.conflictDup 4 6 8 10)
theorem t74809_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,7,0,9,4] [] [] t74809 = true := by
  decide +kernel
def t74808 : CertTree := (.branch false t113770 [(2,t113771),(8,t113772)])
theorem t74808_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,7,9,0,4] [] [] t74808 = true := by
  dsimp only [t74808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113770_ok,t113771_ok,t113772_ok]
  decide +kernel
def t74807 : CertTree := (.conflictDup 2 4 5 7)
theorem t74807_ok : checkTreeNode 11 72 10 [1,2,9,6,5,8,7,0,0,4] [] [] t74807 = true := by
  decide +kernel
def t74806 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t74806_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,7,0,0,4] [9] [] t74806 = true := by
  decide +kernel
def t74805 : CertTree := (.branch false t113767 [(2,t113768),(6,t113769)])
theorem t74805_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,0,8,9,4] [] [] t74805 = true := by
  dsimp only [t74805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113767_ok,t113768_ok,t113769_ok]
  decide +kernel
def t74804 : CertTree := (.branch false t113764 [(2,t113765),(8,t113766)])
theorem t74804_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,9,8,0,4] [] [] t74804 = true := by
  dsimp only [t74804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113764_ok,t113765_ok,t113766_ok]
  decide +kernel
def t74803 : CertTree := (.conflictDup 0 3 4 6)
theorem t74803_ok : checkTreeNode 11 72 10 [1,2,9,6,5,7,0,8,0,4] [] [] t74803 = true := by
  decide +kernel
def t74802 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74802_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,0,8,0,4] [9] [] t74802 = true := by
  decide +kernel
def t74801 : CertTree := (.branch false t113761 [(2,t113762),(7,t113763)])
theorem t74801_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,8,0,9,4] [] [] t74801 = true := by
  dsimp only [t74801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113761_ok,t113762_ok,t113763_ok]
  decide +kernel
def t74800 : CertTree := (.branch false t113758 [(2,t113759),(8,t113760)])
theorem t74800_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,8,9,0,4] [] [] t74800 = true := by
  dsimp only [t74800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113758_ok,t113759_ok,t113760_ok]
  decide +kernel
def t74799 : CertTree := (.conflictDup 2 4 5 7)
theorem t74799_ok : checkTreeNode 11 72 10 [1,2,9,6,5,7,8,0,0,4] [] [] t74799 = true := by
  decide +kernel
def t74798 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t74798_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,8,0,0,4] [9] [] t74798 = true := by
  decide +kernel
def t74797 : CertTree := (.branch false t113753 [(3,t113754),(5,t113755),(6,t113756),(8,t113757)])
theorem t74797_ok : checkTreeNode 11 72 10 [1,2,6,0,5,0,0,7,0,4] [] [] t74797 = true := by
  dsimp only [t74797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113753_ok,t113754_ok,t113755_ok,t113756_ok,t113757_ok]
  decide +kernel
def t74796 : CertTree := (.branch false t113748 [(3,t113749),(5,t113750),(7,t113751),(8,t113752)])
theorem t74796_ok : checkTreeNode 11 72 10 [1,2,6,0,5,0,7,0,0,4] [] [] t74796 = true := by
  dsimp only [t74796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113748_ok,t113749_ok,t113750_ok,t113751_ok,t113752_ok]
  decide +kernel
def t42130 : CertTree := (.branch false t74854 [(2,t74855),(3,t74856),(6,t74857)])
theorem t42130_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,0,7,8,4] [] [] t42130 = true := by
  dsimp only [t42130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74854_ok,t74855_ok,t74856_ok,t74857_ok]
  decide +kernel
def t42129 : CertTree := (.branch false t74850 [(2,t74851),(3,t74852),(8,t74853)])
theorem t42129_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,8,7,0,4] [] [] t42129 = true := by
  dsimp only [t42129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74850_ok,t74851_ok,t74852_ok,t74853_ok]
  decide +kernel
def t42128 : CertTree := (.branch false t74846 [(2,t74847),(6,t74848),(8,t74849)])
theorem t42128_ok : checkTreeNode 11 72 9 [1,2,0,8,5,6,0,7,0,4] [] [] t42128 = true := by
  dsimp only [t42128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74846_ok,t74847_ok,t74848_ok,t74849_ok]
  decide +kernel
def t42127 : CertTree := (.conflictDup 0 3 4 6)
theorem t42127_ok : checkTreeNode 11 72 9 [1,2,8,0,5,6,0,7,0,4] [] [] t42127 = true := by
  decide +kernel
def t42126 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t42126_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,0,7,0,4] [8] [] t42126 = true := by
  decide +kernel
def t42125 : CertTree := (.branch false t74842 [(2,t74843),(3,t74844),(7,t74845)])
theorem t42125_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,7,0,8,4] [] [] t42125 = true := by
  dsimp only [t42125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74842_ok,t74843_ok,t74844_ok,t74845_ok]
  decide +kernel
def t42124 : CertTree := (.branch false t74838 [(2,t74839),(3,t74840),(8,t74841)])
theorem t42124_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,7,8,0,4] [] [] t42124 = true := by
  dsimp only [t42124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74838_ok,t74839_ok,t74840_ok,t74841_ok]
  decide +kernel
def t42123 : CertTree := (.conflictDup 3 5 5 7)
theorem t42123_ok : checkTreeNode 11 72 9 [1,2,0,8,5,6,7,0,0,4] [] [] t42123 = true := by
  decide +kernel
def t42122 : CertTree := (.conflictDup 0 3 4 6)
theorem t42122_ok : checkTreeNode 11 72 9 [1,2,8,0,5,6,7,0,0,4] [] [] t42122 = true := by
  decide +kernel
def t42121 : CertTree := (.dual 10005 [(556,p 0xaaa520e290614828f34618830c2),(555,p 0xa94840d1c318818c2),(556,p 0xa94840b1c318818c2)] [])
theorem t42121_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,7,0,0,4] [8] [] t42121 = true := by
  decide +kernel
def t42120 : CertTree := (.conflictDup 3 5 8 10)
theorem t42120_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,0,0,8,4] [] [] t42120 = true := by
  decide +kernel
def t42119 : CertTree := (.branch false t74834 [(2,t74835),(6,t74836),(8,t74837)])
theorem t42119_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,0,8,0,4] [] [] t42119 = true := by
  dsimp only [t42119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74834_ok,t74835_ok,t74836_ok,t74837_ok]
  decide +kernel
def t42118 : CertTree := (.branch false t74830 [(2,t74831),(7,t74832),(8,t74833)])
theorem t42118_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,8,0,0,4] [] [] t42118 = true := by
  dsimp only [t42118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74830_ok,t74831_ok,t74832_ok,t74833_ok]
  decide +kernel
def t42117 : CertTree := (.conflictDup 0 3 4 6)
theorem t42117_ok : checkTreeNode 11 72 9 [1,2,8,7,5,6,0,0,0,4] [] [] t42117 = true := by
  decide +kernel
def t42116 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t42116_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,0,0,0,4] [8] [] t42116 = true := by
  decide +kernel
def t42115 : CertTree := (.branch false t74826 [(2,t74827),(5,t74828),(6,t74829)])
theorem t42115_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,0,7,8,4] [] [] t42115 = true := by
  dsimp only [t42115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74826_ok,t74827_ok,t74828_ok,t74829_ok]
  decide +kernel
def t42114 : CertTree := (.branch false t74822 [(2,t74823),(5,t74824),(8,t74825)])
theorem t42114_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,8,7,0,4] [] [] t42114 = true := by
  dsimp only [t42114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74822_ok,t74823_ok,t74824_ok,t74825_ok]
  decide +kernel
def t42113 : CertTree := (.branch false t74818 [(2,t74819),(6,t74820),(8,t74821)])
theorem t42113_ok : checkTreeNode 11 72 9 [1,2,0,6,5,8,0,7,0,4] [] [] t42113 = true := by
  dsimp only [t42113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74818_ok,t74819_ok,t74820_ok,t74821_ok]
  decide +kernel
def t42112 : CertTree := (.conflictDup 0 3 3 5)
theorem t42112_ok : checkTreeNode 11 72 9 [1,2,8,6,5,0,0,7,0,4] [] [] t42112 = true := by
  decide +kernel
def t42111 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t42111_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,0,7,0,4] [8] [] t42111 = true := by
  decide +kernel
def t42110 : CertTree := (.branch false t74814 [(2,t74815),(5,t74816),(7,t74817)])
theorem t42110_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,7,0,8,4] [] [] t42110 = true := by
  dsimp only [t42110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74814_ok,t74815_ok,t74816_ok,t74817_ok]
  decide +kernel
def t42109 : CertTree := (.branch false t74810 [(2,t74811),(5,t74812),(8,t74813)])
theorem t42109_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,7,8,0,4] [] [] t42109 = true := by
  dsimp only [t42109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74810_ok,t74811_ok,t74812_ok,t74813_ok]
  decide +kernel
def t42108 : CertTree := (.branch false t74806 [(2,t74807),(7,t74808),(8,t74809)])
theorem t42108_ok : checkTreeNode 11 72 9 [1,2,0,6,5,8,7,0,0,4] [] [] t42108 = true := by
  dsimp only [t42108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74806_ok,t74807_ok,t74808_ok,t74809_ok]
  decide +kernel
def t42107 : CertTree := (.conflictDup 0 3 3 5)
theorem t42107_ok : checkTreeNode 11 72 9 [1,2,8,6,5,0,7,0,0,4] [] [] t42107 = true := by
  decide +kernel
def t42106 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t42106_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,7,0,0,4] [8] [] t42106 = true := by
  decide +kernel
def t42105 : CertTree := (.conflictDup 4 6 8 10)
theorem t42105_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,0,0,8,4] [] [] t42105 = true := by
  decide +kernel
def t42104 : CertTree := (.branch false t74802 [(2,t74803),(6,t74804),(8,t74805)])
theorem t42104_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,0,8,0,4] [] [] t42104 = true := by
  dsimp only [t42104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74802_ok,t74803_ok,t74804_ok,t74805_ok]
  decide +kernel
def t42103 : CertTree := (.branch false t74798 [(2,t74799),(7,t74800),(8,t74801)])
theorem t42103_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,8,0,0,4] [] [] t42103 = true := by
  dsimp only [t42103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74798_ok,t74799_ok,t74800_ok,t74801_ok]
  decide +kernel
def t42102 : CertTree := (.conflictDup 0 3 3 5)
theorem t42102_ok : checkTreeNode 11 72 9 [1,2,8,6,5,7,0,0,0,4] [] [] t42102 = true := by
  decide +kernel
def t42101 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t42101_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,0,0,0,4] [8] [] t42101 = true := by
  decide +kernel
def t42100 : CertTree := (.advance 0 3 t74797)
theorem t42100_ok : checkTreeNode 11 72 9 [1,2,6,0,5,0,0,7,0,4] [] [] t42100 = true := by
  dsimp only [t42100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74797_ok]
  decide +kernel
def t42099 : CertTree := (.advance 0 3 t74796)
theorem t42099_ok : checkTreeNode 11 72 9 [1,2,6,0,5,0,7,0,0,4] [] [] t42099 = true := by
  dsimp only [t42099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74796_ok]
  decide +kernel
def t20093 : CertTree := (.conflictDup 4 6 8 10)
theorem t20093_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,0,7,4] [] [] t20093 = true := by
  decide +kernel
def t20092 : CertTree := (.branch false t42126 [(2,t42127),(3,t42128),(6,t42129),(8,t42130)])
theorem t20092_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,7,0,4] [] [] t20092 = true := by
  dsimp only [t20092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42126_ok,t42127_ok,t42128_ok,t42129_ok,t42130_ok]
  decide +kernel
def t20091 : CertTree := (.branch false t42121 [(2,t42122),(3,t42123),(7,t42124),(8,t42125)])
theorem t20091_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,7,0,0,4] [] [] t20091 = true := by
  dsimp only [t20091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42121_ok,t42122_ok,t42123_ok,t42124_ok,t42125_ok]
  decide +kernel
def t20090 : CertTree := (.branch false t42116 [(2,t42117),(6,t42118),(7,t42119),(8,t42120)])
theorem t20090_ok : checkTreeNode 11 72 8 [1,2,0,7,5,6,0,0,0,4] [] [] t20090 = true := by
  dsimp only [t20090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42116_ok,t42117_ok,t42118_ok,t42119_ok,t42120_ok]
  decide +kernel
def t20089 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t20089_ok : checkTreeNode 11 72 8 [1,2,7,0,5,6,0,0,0,4] [] [] t20089 = true := by
  decide +kernel
def t20088 : CertTree := (.dual 9999 [(256,p 0x1555524e610728f34618830c2),(1539,p 0x155511ce60e728d1c318818c2),(513,p 0xaa678e730d1c318818c2),(256,p 0x2a88e738b1c318818c2)] [])
theorem t20088_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,0,0,4] [7] [] t20088 = true := by
  decide +kernel
def t20087 : CertTree := (.conflictDup 3 5 8 10)
theorem t20087_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,0,7,4] [] [] t20087 = true := by
  decide +kernel
def t20086 : CertTree := (.branch false t42111 [(2,t42112),(5,t42113),(6,t42114),(8,t42115)])
theorem t20086_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,7,0,4] [] [] t20086 = true := by
  dsimp only [t20086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42111_ok,t42112_ok,t42113_ok,t42114_ok,t42115_ok]
  decide +kernel
def t20085 : CertTree := (.branch false t42106 [(2,t42107),(5,t42108),(7,t42109),(8,t42110)])
theorem t20085_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,7,0,0,4] [] [] t20085 = true := by
  dsimp only [t20085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42106_ok,t42107_ok,t42108_ok,t42109_ok,t42110_ok]
  decide +kernel
def t20084 : CertTree := (.branch false t42101 [(2,t42102),(6,t42103),(7,t42104),(8,t42105)])
theorem t20084_ok : checkTreeNode 11 72 8 [1,2,0,6,5,7,0,0,0,4] [] [] t20084 = true := by
  dsimp only [t20084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42101_ok,t42102_ok,t42103_ok,t42104_ok,t42105_ok]
  decide +kernel
def t20083 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t20083_ok : checkTreeNode 11 72 8 [1,2,7,6,5,0,0,0,0,4] [] [] t20083 = true := by
  decide +kernel
def t20082 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t20082_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,0,0,4] [7] [] t20082 = true := by
  decide +kernel
def t20081 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t20081_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,0,0,7,4] [] [] t20081 = true := by
  decide +kernel
def t20080 : CertTree := (.advance 1 3 t42100)
theorem t20080_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,0,7,0,4] [] [] t20080 = true := by
  dsimp only [t20080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42100_ok]
  decide +kernel
def t20079 : CertTree := (.advance 1 3 t42099)
theorem t20079_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,7,0,0,4] [] [] t20079 = true := by
  dsimp only [t20079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42099_ok]
  decide +kernel
def t20078 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t20078_ok : checkTreeNode 11 72 8 [1,2,6,0,5,7,0,0,0,4] [] [] t20078 = true := by
  decide +kernel
def t20077 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t20077_ok : checkTreeNode 11 72 8 [1,2,6,7,5,0,0,0,0,4] [] [] t20077 = true := by
  decide +kernel
def t20076 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t20076_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,0,0,0,4] [7] [] t20076 = true := by
  decide +kernel
def t7181 : CertTree := (.branch false t20088 [(2,t20089),(3,t20090),(6,t20091),(7,t20092),(8,t20093)])
theorem t7181_ok : checkTreeNode 11 72 7 [1,2,0,0,5,6,0,0,0,4] [] [] t7181 = true := by
  dsimp only [t7181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20088_ok,t20089_ok,t20090_ok,t20091_ok,t20092_ok,t20093_ok]
  decide +kernel
def t7180 : CertTree := (.branch false t20082 [(2,t20083),(5,t20084),(6,t20085),(7,t20086),(8,t20087)])
theorem t7180_ok : checkTreeNode 11 72 7 [1,2,0,6,5,0,0,0,0,4] [] [] t7180 = true := by
  dsimp only [t7180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20082_ok,t20083_ok,t20084_ok,t20085_ok,t20086_ok,t20087_ok]
  decide +kernel
def t7179 : CertTree := (.branch false t20076 [(3,t20077),(5,t20078),(6,t20079),(7,t20080),(8,t20081)])
theorem t7179_ok : checkTreeNode 11 72 7 [1,2,6,0,5,0,0,0,0,4] [] [] t7179 = true := by
  dsimp only [t7179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20076_ok,t20077_ok,t20078_ok,t20079_ok,t20080_ok,t20081_ok]
  decide +kernel
end Pure11L72
