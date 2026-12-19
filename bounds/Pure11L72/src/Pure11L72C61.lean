import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208142 : CertTree := (.conflictDup 3 6 6 10)
theorem t208142_ok : checkTreeNode 11 72 14 [1,0,2,9,10,6,13,4,3,5] [] [] t208142 = true := by
  decide +kernel
def t208141 : CertTree := (.conflictDup 0 3 4 6)
theorem t208141_ok : checkTreeNode 11 72 14 [1,13,2,9,10,6,0,4,3,5] [] [] t208141 = true := by
  decide +kernel
def t208140 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208140_ok : checkTreeNode 11 72 14 [1,0,2,9,10,6,0,4,3,5] [13] [] t208140 = true := by
  decide +kernel
def t208139 : CertTree := (.conflictDup 3 6 6 10)
theorem t208139_ok : checkTreeNode 11 72 14 [1,0,2,9,6,10,13,4,3,5] [] [] t208139 = true := by
  decide +kernel
def t208138 : CertTree := (.conflictDup 0 3 4 6)
theorem t208138_ok : checkTreeNode 11 72 14 [1,13,2,9,6,10,0,4,3,5] [] [] t208138 = true := by
  decide +kernel
def t208137 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208137_ok : checkTreeNode 11 72 14 [1,0,2,9,6,10,0,4,3,5] [13] [] t208137 = true := by
  decide +kernel
def t184756 : CertTree := (.branch false t208140 [(1,t208141),(6,t208142)])
theorem t184756_ok : checkTreeNode 11 72 13 [1,0,2,9,10,6,0,4,3,5] [] [] t184756 = true := by
  dsimp only [t184756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208140_ok,t208141_ok,t208142_ok]
  decide +kernel
def t184755 : CertTree := (.branch false t208137 [(1,t208138),(6,t208139)])
theorem t184755_ok : checkTreeNode 11 72 13 [1,0,2,9,6,10,0,4,3,5] [] [] t184755 = true := by
  dsimp only [t184755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208137_ok,t208138_ok,t208139_ok]
  decide +kernel
def t184754 : CertTree := (.conflictDup 3 5 6 9)
theorem t184754_ok : checkTreeNode 11 72 13 [1,0,2,8,11,5,12,4,3,6] [] [] t184754 = true := by
  decide +kernel
def t184753 : CertTree := (.conflictDup 0 2 7 10)
theorem t184753_ok : checkTreeNode 11 72 13 [1,12,2,8,11,5,0,4,3,6] [] [] t184753 = true := by
  decide +kernel
def t184752 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t184752_ok : checkTreeNode 11 72 13 [1,0,2,8,11,5,0,4,3,6] [12] [] t184752 = true := by
  decide +kernel
def t152755 : CertTree := (.advance 7 10 t184756)
theorem t152755_ok : checkTreeNode 11 72 12 [1,0,2,9,10,6,0,4,3,5] [] [] t152755 = true := by
  dsimp only [t152755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184756_ok]
  decide +kernel
def t152754 : CertTree := (.advance 7 10 t184755)
theorem t152754_ok : checkTreeNode 11 72 12 [1,0,2,9,6,10,0,4,3,5] [] [] t152754 = true := by
  dsimp only [t152754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184755_ok]
  decide +kernel
def t152753 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152753_ok : checkTreeNode 11 72 12 [1,0,2,8,0,5,11,4,3,6] [] [] t152753 = true := by
  decide +kernel
def t152752 : CertTree := (.branch false t184752 [(1,t184753),(6,t184754)])
theorem t152752_ok : checkTreeNode 11 72 12 [1,0,2,8,11,5,0,4,3,6] [] [] t152752 = true := by
  dsimp only [t152752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184752_ok,t184753_ok,t184754_ok]
  decide +kernel
def t152751 : CertTree := (.conflictDup 1 3 7 10)
theorem t152751_ok : checkTreeNode 11 72 12 [1,11,2,8,0,5,0,4,3,6] [] [] t152751 = true := by
  decide +kernel
def t152750 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t152750_ok : checkTreeNode 11 72 12 [1,0,2,8,0,5,0,4,3,6] [11] [] t152750 = true := by
  decide +kernel
def t114663 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t114663_ok : checkTreeNode 11 72 11 [1,0,2,0,9,6,10,4,3,5] [] [] t114663 = true := by
  decide +kernel
def t114662 : CertTree := (.conflictDup 2 4 7 10)
theorem t114662_ok : checkTreeNode 11 72 11 [1,0,2,10,9,6,0,4,3,5] [] [] t114662 = true := by
  decide +kernel
def t114661 : CertTree := (.conflictDup 1 3 7 10)
theorem t114661_ok : checkTreeNode 11 72 11 [1,10,2,0,9,6,0,4,3,5] [] [] t114661 = true := by
  decide +kernel
def t114660 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114660_ok : checkTreeNode 11 72 11 [1,0,2,0,9,6,0,4,3,5] [10] [] t114660 = true := by
  decide +kernel
def t114659 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114659_ok : checkTreeNode 11 72 11 [1,0,2,9,0,6,10,4,3,5] [] [] t114659 = true := by
  decide +kernel
def t114658 : CertTree := (.advance 2 4 t152755)
theorem t114658_ok : checkTreeNode 11 72 11 [1,0,2,9,10,6,0,4,3,5] [] [] t114658 = true := by
  dsimp only [t114658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152755_ok]
  decide +kernel
def t114657 : CertTree := (.conflictDup 1 3 7 10)
theorem t114657_ok : checkTreeNode 11 72 11 [1,10,2,9,0,6,0,4,3,5] [] [] t114657 = true := by
  decide +kernel
def t114656 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114656_ok : checkTreeNode 11 72 11 [1,0,2,9,0,6,0,4,3,5] [10] [] t114656 = true := by
  decide +kernel
def t114655 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t114655_ok : checkTreeNode 11 72 11 [1,0,2,0,6,9,10,4,3,5] [] [] t114655 = true := by
  decide +kernel
def t114654 : CertTree := (.conflictDup 2 4 7 10)
theorem t114654_ok : checkTreeNode 11 72 11 [1,0,2,10,6,9,0,4,3,5] [] [] t114654 = true := by
  decide +kernel
def t114653 : CertTree := (.conflictDup 1 3 7 10)
theorem t114653_ok : checkTreeNode 11 72 11 [1,10,2,0,6,9,0,4,3,5] [] [] t114653 = true := by
  decide +kernel
def t114652 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114652_ok : checkTreeNode 11 72 11 [1,0,2,0,6,9,0,4,3,5] [10] [] t114652 = true := by
  decide +kernel
def t114651 : CertTree := (.conflictDup 2 5 6 9)
theorem t114651_ok : checkTreeNode 11 72 11 [1,0,2,9,6,0,10,4,3,5] [] [] t114651 = true := by
  decide +kernel
def t114650 : CertTree := (.advance 2 4 t152754)
theorem t114650_ok : checkTreeNode 11 72 11 [1,0,2,9,6,10,0,4,3,5] [] [] t114650 = true := by
  dsimp only [t114650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152754_ok]
  decide +kernel
def t114649 : CertTree := (.conflictDup 1 3 7 10)
theorem t114649_ok : checkTreeNode 11 72 11 [1,10,2,9,6,0,0,4,3,5] [] [] t114649 = true := by
  decide +kernel
def t114648 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t114648_ok : checkTreeNode 11 72 11 [1,0,2,9,6,0,0,4,3,5] [10] [] t114648 = true := by
  decide +kernel
def t114647 : CertTree := (.branch false t152750 [(1,t152751),(4,t152752),(6,t152753)])
theorem t114647_ok : checkTreeNode 11 72 11 [1,0,2,8,0,5,0,4,3,6] [] [] t114647 = true := by
  dsimp only [t114647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152750_ok,t152751_ok,t152752_ok,t152753_ok]
  decide +kernel
def t75880 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t75880_ok : checkTreeNode 11 72 10 [1,0,2,0,0,6,9,4,3,5] [] [] t75880 = true := by
  decide +kernel
def t75879 : CertTree := (.branch false t114660 [(1,t114661),(3,t114662),(6,t114663)])
theorem t75879_ok : checkTreeNode 11 72 10 [1,0,2,0,9,6,0,4,3,5] [] [] t75879 = true := by
  dsimp only [t75879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114660_ok,t114661_ok,t114662_ok,t114663_ok]
  decide +kernel
def t75878 : CertTree := (.branch false t114656 [(1,t114657),(4,t114658),(6,t114659)])
theorem t75878_ok : checkTreeNode 11 72 10 [1,0,2,9,0,6,0,4,3,5] [] [] t75878 = true := by
  dsimp only [t75878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114656_ok,t114657_ok,t114658_ok,t114659_ok]
  decide +kernel
def t75877 : CertTree := (.conflictDup 0 3 7 10)
theorem t75877_ok : checkTreeNode 11 72 10 [1,9,2,0,0,6,0,4,3,5] [] [] t75877 = true := by
  decide +kernel
def t75876 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t75876_ok : checkTreeNode 11 72 10 [1,0,2,0,0,6,0,4,3,5] [9] [] t75876 = true := by
  decide +kernel
def t75875 : CertTree := (.dual 8 [(1,p 0x98e628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t75875_ok : checkTreeNode 11 72 10 [1,0,2,0,6,0,9,4,3,5] [] [] t75875 = true := by
  decide +kernel
def t75874 : CertTree := (.branch false t114652 [(1,t114653),(3,t114654),(6,t114655)])
theorem t75874_ok : checkTreeNode 11 72 10 [1,0,2,0,6,9,0,4,3,5] [] [] t75874 = true := by
  dsimp only [t75874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114652_ok,t114653_ok,t114654_ok,t114655_ok]
  decide +kernel
def t75873 : CertTree := (.branch false t114648 [(1,t114649),(5,t114650),(6,t114651)])
theorem t75873_ok : checkTreeNode 11 72 10 [1,0,2,9,6,0,0,4,3,5] [] [] t75873 = true := by
  dsimp only [t75873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114648_ok,t114649_ok,t114650_ok,t114651_ok]
  decide +kernel
def t75872 : CertTree := (.conflictDup 0 3 7 10)
theorem t75872_ok : checkTreeNode 11 72 10 [1,9,2,0,6,0,0,4,3,5] [] [] t75872 = true := by
  decide +kernel
def t75871 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t75871_ok : checkTreeNode 11 72 10 [1,0,2,0,6,0,0,4,3,5] [9] [] t75871 = true := by
  decide +kernel
def t75870 : CertTree := (.advance 2 4 t114647)
theorem t75870_ok : checkTreeNode 11 72 10 [1,0,2,8,0,5,0,4,3,6] [] [] t75870 = true := by
  dsimp only [t75870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114647_ok]
  decide +kernel
def t42979 : CertTree := (.branch false t75876 [(1,t75877),(3,t75878),(4,t75879),(6,t75880)])
theorem t42979_ok : checkTreeNode 11 72 9 [1,0,2,0,0,6,0,4,3,5] [] [] t42979 = true := by
  dsimp only [t42979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75876_ok,t75877_ok,t75878_ok,t75879_ok,t75880_ok]
  decide +kernel
def t42978 : CertTree := (.branch false t75871 [(1,t75872),(3,t75873),(5,t75874),(6,t75875)])
theorem t42978_ok : checkTreeNode 11 72 9 [1,0,2,0,6,0,0,4,3,5] [] [] t42978 = true := by
  dsimp only [t42978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75871_ok,t75872_ok,t75873_ok,t75874_ok,t75875_ok]
  decide +kernel
def t42977 : CertTree := (.conflictDup 5 7 7 10)
theorem t42977_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,8,4,3,6] [] [] t42977 = true := by
  decide +kernel
def t42976 : CertTree := (.conflictDup 4 6 7 10)
theorem t42976_ok : checkTreeNode 11 72 9 [1,0,2,0,8,5,0,4,3,6] [] [] t42976 = true := by
  decide +kernel
def t42975 : CertTree := (.advance 8 10 t75870)
theorem t42975_ok : checkTreeNode 11 72 9 [1,0,2,8,0,5,0,4,3,6] [] [] t42975 = true := by
  dsimp only [t42975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75870_ok]
  decide +kernel
def t42974 : CertTree := (.conflictDup 0 2 8 10)
theorem t42974_ok : checkTreeNode 11 72 9 [1,8,2,0,0,5,0,4,3,6] [] [] t42974 = true := by
  decide +kernel
def t42973 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t42973_ok : checkTreeNode 11 72 9 [1,0,2,0,0,5,0,4,3,6] [8] [] t42973 = true := by
  decide +kernel
def t42972 : CertTree := (.conflictDup 4 6 8 10)
theorem t42972_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,4,3,8] [] [] t42972 = true := by
  decide +kernel
def t42971 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t42971_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,8,4,3,0] [] [] t42971 = true := by
  decide +kernel
def t42970 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t42970_ok : checkTreeNode 11 72 9 [1,0,2,8,6,5,0,4,3,0] [] [] t42970 = true := by
  decide +kernel
def t42969 : CertTree := (.conflictDup 0 3 4 6)
theorem t42969_ok : checkTreeNode 11 72 9 [1,8,2,0,6,5,0,4,3,0] [] [] t42969 = true := by
  decide +kernel
def t42968 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t42968_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,0,4,3,0] [8] [] t42968 = true := by
  decide +kernel
def t42967 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t42967_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,8,4,3,6] [] [] t42967 = true := by
  decide +kernel
def t42966 : CertTree := (.conflictDup 4 6 7 10)
theorem t42966_ok : checkTreeNode 11 72 9 [1,0,2,0,5,8,0,4,3,6] [] [] t42966 = true := by
  decide +kernel
def t42965 : CertTree := (.conflictDup 3 5 7 10)
theorem t42965_ok : checkTreeNode 11 72 9 [1,0,2,8,5,0,0,4,3,6] [] [] t42965 = true := by
  decide +kernel
def t42964 : CertTree := (.conflictDup 0 2 8 10)
theorem t42964_ok : checkTreeNode 11 72 9 [1,8,2,0,5,0,0,4,3,6] [] [] t42964 = true := by
  decide +kernel
def t42963 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42963_ok : checkTreeNode 11 72 9 [1,0,2,0,5,0,0,4,3,6] [8] [] t42963 = true := by
  decide +kernel
def t42962 : CertTree := (.conflictDup 4 6 8 10)
theorem t42962_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,4,3,8] [] [] t42962 = true := by
  decide +kernel
def t42961 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t42961_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,8,4,3,0] [] [] t42961 = true := by
  decide +kernel
def t42960 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t42960_ok : checkTreeNode 11 72 9 [1,0,2,8,5,6,0,4,3,0] [] [] t42960 = true := by
  decide +kernel
def t42959 : CertTree := (.conflictDup 0 3 4 6)
theorem t42959_ok : checkTreeNode 11 72 9 [1,8,2,0,5,6,0,4,3,0] [] [] t42959 = true := by
  decide +kernel
def t42958 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t42958_ok : checkTreeNode 11 72 9 [1,0,2,0,5,6,0,4,3,0] [8] [] t42958 = true := by
  decide +kernel
def t20838 : CertTree := (.advance 8 10 t42979)
theorem t20838_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,0,4,3,5] [] [] t20838 = true := by
  dsimp only [t20838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42979_ok]
  decide +kernel
def t20837 : CertTree := (.advance 8 10 t42978)
theorem t20837_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,0,4,3,5] [] [] t20837 = true := by
  dsimp only [t20837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42978_ok]
  decide +kernel
def t20836 : CertTree := (.branch false t42973 [(1,t42974),(3,t42975),(4,t42976),(6,t42977)])
theorem t20836_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,0,4,3,6] [] [] t20836 = true := by
  dsimp only [t20836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42973_ok,t42974_ok,t42975_ok,t42976_ok,t42977_ok]
  decide +kernel
def t20835 : CertTree := (.branch false t42968 [(1,t42969),(3,t42970),(6,t42971),(9,t42972)])
theorem t20835_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,4,3,0] [] [] t20835 = true := by
  dsimp only [t20835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42968_ok,t42969_ok,t42970_ok,t42971_ok,t42972_ok]
  decide +kernel
def t20834 : CertTree := (.branch false t42963 [(1,t42964),(3,t42965),(5,t42966),(6,t42967)])
theorem t20834_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,0,4,3,6] [] [] t20834 = true := by
  dsimp only [t20834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42963_ok,t42964_ok,t42965_ok,t42966_ok,t42967_ok]
  decide +kernel
def t20833 : CertTree := (.branch false t42958 [(1,t42959),(3,t42960),(6,t42961),(9,t42962)])
theorem t20833_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,4,3,0] [] [] t20833 = true := by
  dsimp only [t20833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42958_ok,t42959_ok,t42960_ok,t42961_ok,t42962_ok]
  decide +kernel
def t7667 : CertTree := (.dual 10002 [(192,p 0x1544b1483122082),(289,p 0x1544b14830e1882),(192,p 0x1534b14830e1882),(1539,p 0xf34b14830e1882),(192,p 0xf2c910830e1882)] [])
theorem t7667_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,6,4,3,5] [] [] t7667 = true := by
  decide +kernel
def t7666 : CertTree := (.advance 7 9 t20838)
theorem t7666_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,0,4,3,5] [] [] t7666 = true := by
  dsimp only [t7666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20838_ok]
  decide +kernel
def t7665 : CertTree := (.advance 7 9 t20837)
theorem t7665_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,0,4,3,5] [] [] t7665 = true := by
  dsimp only [t7665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20837_ok]
  decide +kernel
def t7664 : CertTree := (.conflictDup 2 4 8 10)
theorem t7664_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,0,4,3,5] [] [] t7664 = true := by
  decide +kernel
def t7663 : CertTree := (.conflictDup 1 3 8 10)
theorem t7663_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,0,4,3,5] [] [] t7663 = true := by
  decide +kernel
def t7662 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7662_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,0,4,3,5] [6] [] t7662 = true := by
  decide +kernel
def t7661 : CertTree := (.advance 7 9 t20836)
theorem t7661_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,4,3,6] [] [] t7661 = true := by
  dsimp only [t7661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20836_ok]
  decide +kernel
def t7660 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7660_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,6,4,3,0] [] [] t7660 = true := by
  decide +kernel
def t7659 : CertTree := (.advance 7 9 t20835)
theorem t7659_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,0,4,3,0] [] [] t7659 = true := by
  dsimp only [t7659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20835_ok]
  decide +kernel
def t7658 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7658_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,0,4,3,0] [] [] t7658 = true := by
  decide +kernel
def t7657 : CertTree := (.conflictDup 0 2 7 9)
theorem t7657_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,0,4,3,0] [] [] t7657 = true := by
  decide +kernel
def t7656 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t7656_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,4,3,0] [6] [] t7656 = true := by
  decide +kernel
def t7655 : CertTree := (.advance 7 9 t20834)
theorem t7655_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,4,3,6] [] [] t7655 = true := by
  dsimp only [t7655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20834_ok]
  decide +kernel
def t7654 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7654_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,6,4,3,0] [] [] t7654 = true := by
  decide +kernel
def t7653 : CertTree := (.advance 7 9 t20833)
theorem t7653_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,0,4,3,0] [] [] t7653 = true := by
  dsimp only [t7653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20833_ok]
  decide +kernel
def t7652 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t7652_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,0,4,3,0] [] [] t7652 = true := by
  decide +kernel
def t7651 : CertTree := (.conflictDup 0 2 7 9)
theorem t7651_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,0,4,3,0] [] [] t7651 = true := by
  decide +kernel
def t7650 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t7650_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,4,3,0] [6] [] t7650 = true := by
  decide +kernel
def t2206 : CertTree := (.branch false t7662 [(1,t7663),(3,t7664),(4,t7665),(5,t7666),(6,t7667)])
theorem t2206_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,4,3,5] [] [] t2206 = true := by
  dsimp only [t2206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7662_ok,t7663_ok,t7664_ok,t7665_ok,t7666_ok,t7667_ok]
  decide +kernel
def t2205 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t2205_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,5,4,3,0] [] [] t2205 = true := by
  decide +kernel
def t2204 : CertTree := (.branch false t7656 [(1,t7657),(3,t7658),(4,t7659),(6,t7660),(9,t7661)])
theorem t2204_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,0,4,3,0] [] [] t2204 = true := by
  dsimp only [t2204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7656_ok,t7657_ok,t7658_ok,t7659_ok,t7660_ok,t7661_ok]
  decide +kernel
def t2203 : CertTree := (.branch false t7650 [(1,t7651),(3,t7652),(5,t7653),(6,t7654),(9,t7655)])
theorem t2203_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,0,4,3,0] [] [] t2203 = true := by
  dsimp only [t2203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7650_ok,t7651_ok,t7652_ok,t7653_ok,t7654_ok,t7655_ok]
  decide +kernel
def t2202 : CertTree := (.conflictDup 2 4 7 9)
theorem t2202_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,0,4,3,0] [] [] t2202 = true := by
  decide +kernel
def t2201 : CertTree := (.conflictDup 1 3 7 9)
theorem t2201_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,0,4,3,0] [] [] t2201 = true := by
  decide +kernel
def t2200 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t2200_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,4,3,0] [5] [] t2200 = true := by
  decide +kernel
def t441 : CertTree := (.dual 10 [(1,p 0x2aaa279a58a41842082102),(1,p 0x2a8a279a48841842082102),(4,p 0x9a279a294a)] [])
theorem t441_ok : checkTreeNode 11 72 5 [1,4,2,0,0,0,0,0,0,3] [] [] t441 = true := by
  decide +kernel
def t440 : CertTree := (.dual 30 [(1,p 0x55555544f1883162882),(2,p 0x5555513cd1483122082),(2,p 0x1554f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t440_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,0,0,0,3] [4] [] t440 = true := by
  decide +kernel
def t438 : CertTree := (.branch false t2200 [(1,t2201),(3,t2202),(4,t2203),(5,t2204),(6,t2205),(9,t2206)])
theorem t438_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,0,4,3,0] [] [] t438 = true := by
  dsimp only [t438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2200_ok,t2201_ok,t2202_ok,t2203_ok,t2204_ok,t2205_ok,t2206_ok]
  decide +kernel
end Pure11L72
