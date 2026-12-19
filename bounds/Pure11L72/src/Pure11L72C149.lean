import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226447 : CertTree := (.conflictDup 3 5 6 8)
theorem t226447_ok : checkTreeNode 11 72 16 [1,7,11,13,4,6,15,2,3,9] [] [] t226447 = true := by
  decide +kernel
def t226446 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226446_ok : checkTreeNode 11 72 16 [1,7,11,13,4,6,0,2,3,9] [15] [] t226446 = true := by
  decide +kernel
def t221671 : CertTree := (.branch false t226446 [(6,t226447)])
theorem t221671_ok : checkTreeNode 11 72 15 [1,7,11,13,4,6,0,2,3,9] [] [] t221671 = true := by
  dsimp only [t221671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226446_ok,t226447_ok]
  decide +kernel
def t210669 : CertTree := (.conflictDup 2 5 5 7)
theorem t210669_ok : checkTreeNode 11 72 14 [1,0,7,10,4,8,13,2,3,6] [] [] t210669 = true := by
  decide +kernel
def t210668 : CertTree := (.conflictDup 0 2 3 5)
theorem t210668_ok : checkTreeNode 11 72 14 [1,13,7,10,4,8,0,2,3,6] [] [] t210668 = true := by
  decide +kernel
def t210667 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210667_ok : checkTreeNode 11 72 14 [1,0,7,10,4,8,0,2,3,6] [13] [] t210667 = true := by
  decide +kernel
def t210666 : CertTree := (.conflictDup 1 3 6 9)
theorem t210666_ok : checkTreeNode 11 72 14 [1,7,11,0,4,6,13,2,3,9] [] [] t210666 = true := by
  decide +kernel
def t210665 : CertTree := (.advance 7 10 t221671)
theorem t210665_ok : checkTreeNode 11 72 14 [1,7,11,13,4,6,0,2,3,9] [] [] t210665 = true := by
  dsimp only [t210665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221671_ok]
  decide +kernel
def t210664 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t210664_ok : checkTreeNode 11 72 14 [1,7,11,0,4,6,0,2,3,9] [13] [] t210664 = true := by
  decide +kernel
def t189320 : CertTree := (.branch false t210667 [(1,t210668),(6,t210669)])
theorem t189320_ok : checkTreeNode 11 72 13 [1,0,7,10,4,8,0,2,3,6] [] [] t189320 = true := by
  dsimp only [t189320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210667_ok,t210668_ok,t210669_ok]
  decide +kernel
def t189319 : CertTree := (.branch false t210664 [(3,t210665),(6,t210666)])
theorem t189319_ok : checkTreeNode 11 72 13 [1,7,11,0,4,6,0,2,3,9] [] [] t189319 = true := by
  dsimp only [t189319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210664_ok,t210665_ok,t210666_ok]
  decide +kernel
def t159132 : CertTree := (.advance 4 6 t189320)
theorem t159132_ok : checkTreeNode 11 72 12 [1,0,7,10,4,8,0,2,3,6] [] [] t159132 = true := by
  dsimp only [t159132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189320_ok]
  decide +kernel
def t159131 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t159131_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,11,2,3,9] [] [] t159131 = true := by
  decide +kernel
def t159130 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t159130_ok : checkTreeNode 11 72 12 [1,7,0,11,4,6,0,2,3,9] [] [] t159130 = true := by
  decide +kernel
def t159129 : CertTree := (.advance 8 10 t189319)
theorem t159129_ok : checkTreeNode 11 72 12 [1,7,11,0,4,6,0,2,3,9] [] [] t159129 = true := by
  dsimp only [t159129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189319_ok]
  decide +kernel
def t159128 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t159128_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,0,2,3,9] [11] [] t159128 = true := by
  decide +kernel
def t122661 : CertTree := (.conflictDup 4 6 6 8)
theorem t122661_ok : checkTreeNode 11 72 11 [1,0,7,0,4,8,10,2,3,6] [] [] t122661 = true := by
  decide +kernel
def t122660 : CertTree := (.advance 7 10 t159132)
theorem t122660_ok : checkTreeNode 11 72 11 [1,0,7,10,4,8,0,2,3,6] [] [] t122660 = true := by
  dsimp only [t122660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159132_ok]
  decide +kernel
def t122659 : CertTree := (.conflictDup 0 2 7 10)
theorem t122659_ok : checkTreeNode 11 72 11 [1,10,7,0,4,8,0,2,3,6] [] [] t122659 = true := by
  decide +kernel
def t122658 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122658_ok : checkTreeNode 11 72 11 [1,0,7,0,4,8,0,2,3,6] [10] [] t122658 = true := by
  decide +kernel
def t122657 : CertTree := (.branch false t159128 [(2,t159129),(3,t159130),(6,t159131)])
theorem t122657_ok : checkTreeNode 11 72 11 [1,7,0,0,4,6,0,2,3,9] [] [] t122657 = true := by
  dsimp only [t122657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159128_ok,t159129_ok,t159130_ok,t159131_ok]
  decide +kernel
def t122656 : CertTree := (.conflictDup 3 5 8 10)
theorem t122656_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,2,3,10] [] [] t122656 = true := by
  decide +kernel
def t122655 : CertTree := (.conflictDup 4 6 6 8)
theorem t122655_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,10,2,3,0] [] [] t122655 = true := by
  decide +kernel
def t122654 : CertTree := (.dual 16 [(1,p 0x54a524529054939849ca),(2,p 0xa94a48a52049ce),(1,p 0x54a5245290),(3,p 0x5294)] [])
theorem t122654_ok : checkTreeNode 11 72 11 [1,6,10,9,4,8,0,2,3,0] [] [] t122654 = true := by
  decide +kernel
def t122653 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t122653_ok : checkTreeNode 11 72 11 [1,6,0,9,4,8,0,2,3,0] [10] [] t122653 = true := by
  decide +kernel
def t122652 : CertTree := (.conflictDup 4 6 8 10)
theorem t122652_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,2,3,10] [] [] t122652 = true := by
  decide +kernel
def t122651 : CertTree := (.conflictDup 3 5 6 8)
theorem t122651_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,10,2,3,0] [] [] t122651 = true := by
  decide +kernel
def t122650 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc),(834,p 0x2a529229482641cc)] [])
theorem t122650_ok : checkTreeNode 11 72 11 [1,6,10,8,4,9,0,2,3,0] [] [] t122650 = true := by
  decide +kernel
def t122649 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t122649_ok : checkTreeNode 11 72 11 [1,6,0,8,4,9,0,2,3,0] [10] [] t122649 = true := by
  decide +kernel
def t83996 : CertTree := (.branch false t122658 [(1,t122659),(3,t122660),(6,t122661)])
theorem t83996_ok : checkTreeNode 11 72 10 [1,0,7,0,4,8,0,2,3,6] [] [] t83996 = true := by
  dsimp only [t83996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122658_ok,t122659_ok,t122660_ok,t122661_ok]
  decide +kernel
def t83995 : CertTree := (.conflictDup 6 8 8 10)
theorem t83995_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,9,2,3,8] [] [] t83995 = true := by
  decide +kernel
def t83994 : CertTree := (.conflictDup 3 5 7 10)
theorem t83994_ok : checkTreeNode 11 72 10 [1,0,7,9,4,6,0,2,3,8] [] [] t83994 = true := by
  decide +kernel
def t83993 : CertTree := (.conflictDup 0 2 4 6)
theorem t83993_ok : checkTreeNode 11 72 10 [1,9,7,0,4,6,0,2,3,8] [] [] t83993 = true := by
  decide +kernel
def t83992 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83992_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,0,2,3,8] [9] [] t83992 = true := by
  decide +kernel
def t83991 : CertTree := (.advance 4 6 t122657)
theorem t83991_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,2,3,9] [] [] t83991 = true := by
  dsimp only [t83991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122657_ok]
  decide +kernel
def t83990 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83990_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,9,2,3,0] [] [] t83990 = true := by
  decide +kernel
def t83989 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83989_ok : checkTreeNode 11 72 10 [1,7,0,9,4,6,0,2,3,0] [] [] t83989 = true := by
  decide +kernel
def t83988 : CertTree := (.dual 5001 [(349,p 0xa94a48a520a94730939478c41862083102),(116,p 0x2a529229482649cc1ce51a2106),(2907,p 0x5294)] [])
theorem t83988_ok : checkTreeNode 11 72 10 [1,7,9,0,4,6,0,2,3,0] [] [] t83988 = true := by
  decide +kernel
def t83987 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83987_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,2,3,0] [9] [] t83987 = true := by
  decide +kernel
def t83986 : CertTree := (.conflictDup 4 6 8 10)
theorem t83986_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,2,3,9] [] [] t83986 = true := by
  decide +kernel
def t83985 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83985_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,9,2,3,0] [] [] t83985 = true := by
  decide +kernel
def t83984 : CertTree := (.branch false t122653 [(2,t122654),(6,t122655),(9,t122656)])
theorem t83984_ok : checkTreeNode 11 72 10 [1,6,0,9,4,8,0,2,3,0] [] [] t83984 = true := by
  dsimp only [t83984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122653_ok,t122654_ok,t122655_ok,t122656_ok]
  decide +kernel
def t83983 : CertTree := (.dual 5000 [(263,p 0xa94a48a520a92730839468a41852082902),(1316,p 0x15294914a40839c2908)] [])
theorem t83983_ok : checkTreeNode 11 72 10 [1,6,9,0,4,8,0,2,3,0] [] [] t83983 = true := by
  decide +kernel
def t83982 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83982_ok : checkTreeNode 11 72 10 [1,6,0,0,4,8,0,2,3,0] [9] [] t83982 = true := by
  decide +kernel
def t83981 : CertTree := (.conflictDup 3 5 8 10)
theorem t83981_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,2,3,9] [] [] t83981 = true := by
  decide +kernel
def t83980 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831431882c518828c2),(1,p 0xa94a48a520528e4c831431882c418820c2)] [])
theorem t83980_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,9,2,3,0] [] [] t83980 = true := by
  decide +kernel
def t83979 : CertTree := (.branch false t122649 [(2,t122650),(6,t122651),(9,t122652)])
theorem t83979_ok : checkTreeNode 11 72 10 [1,6,0,8,4,9,0,2,3,0] [] [] t83979 = true := by
  dsimp only [t83979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122649_ok,t122650_ok,t122651_ok,t122652_ok]
  decide +kernel
def t83978 : CertTree := (.dual 10001 [(833,p 0x2a529229482a98c62863103186),(834,p 0x15294914a4134463143188)] [])
theorem t83978_ok : checkTreeNode 11 72 10 [1,6,9,8,4,0,0,2,3,0] [] [] t83978 = true := by
  decide +kernel
def t83977 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t83977_ok : checkTreeNode 11 72 10 [1,6,0,8,4,0,0,2,3,0] [9] [] t83977 = true := by
  decide +kernel
def t49970 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t49970_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,8,2,3,6] [] [] t49970 = true := by
  decide +kernel
def t49969 : CertTree := (.advance 8 10 t83996)
theorem t49969_ok : checkTreeNode 11 72 9 [1,0,7,0,4,8,0,2,3,6] [] [] t49969 = true := by
  dsimp only [t49969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83996_ok]
  decide +kernel
def t49968 : CertTree := (.dual 2 [(1,p 0x44d18c50a1082)] [])
theorem t49968_ok : checkTreeNode 11 72 9 [1,0,7,8,4,0,0,2,3,6] [] [] t49968 = true := by
  decide +kernel
def t49967 : CertTree := (.conflictDup 0 2 8 10)
theorem t49967_ok : checkTreeNode 11 72 9 [1,8,7,0,4,0,0,2,3,6] [] [] t49967 = true := by
  decide +kernel
def t49966 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49966_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,0,2,3,6] [8] [] t49966 = true := by
  decide +kernel
def t49965 : CertTree := (.branch false t83992 [(1,t83993),(3,t83994),(6,t83995)])
theorem t49965_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,2,3,8] [] [] t49965 = true := by
  dsimp only [t49965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83992_ok,t83993_ok,t83994_ok,t83995_ok]
  decide +kernel
def t49964 : CertTree := (.conflictDup 4 6 6 8)
theorem t49964_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,8,2,3,0] [] [] t49964 = true := by
  decide +kernel
def t49963 : CertTree := (.dual 16 [(1,p 0x2a529229482a49cc24e5162882),(2,p 0x54a524529024e70e1082),(1,p 0x2a529229480a1082),(3,p 0x5294)] [])
theorem t49963_ok : checkTreeNode 11 72 9 [1,0,7,8,4,6,0,2,3,0] [] [] t49963 = true := by
  decide +kernel
def t49962 : CertTree := (.dual 8 [(1,p 0xa94a48a520992730839468c41842082102),(5,p 0x5294)] [])
theorem t49962_ok : checkTreeNode 11 72 9 [1,8,7,0,4,6,0,2,3,0] [] [] t49962 = true := by
  decide +kernel
def t49961 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49961_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,2,3,0] [8] [] t49961 = true := by
  decide +kernel
def t49960 : CertTree := (.branch false t83987 [(2,t83988),(3,t83989),(6,t83990),(9,t83991)])
theorem t49960_ok : checkTreeNode 11 72 9 [1,7,0,0,4,6,0,2,3,0] [] [] t49960 = true := by
  dsimp only [t49960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83987_ok,t83988_ok,t83989_ok,t83990_ok,t83991_ok]
  decide +kernel
def t49959 : CertTree := (.conflictDup 6 8 8 10)
theorem t49959_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,8,2,3,7] [] [] t49959 = true := by
  decide +kernel
def t49958 : CertTree := (.conflictDup 4 6 7 10)
theorem t49958_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,0,2,3,7] [] [] t49958 = true := by
  decide +kernel
def t49957 : CertTree := (.conflictDup 3 5 7 10)
theorem t49957_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,0,2,3,7] [] [] t49957 = true := by
  decide +kernel
def t49956 : CertTree := (.dual 8 [(1,p 0x133463142908),(2,p 0x113463142908),(1,p 0xf3463142908)] [])
theorem t49956_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,0,2,3,7] [] [] t49956 = true := by
  decide +kernel
def t49955 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49955_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,0,2,3,7] [8] [] t49955 = true := by
  decide +kernel
def t49954 : CertTree := (.conflictDup 4 6 8 10)
theorem t49954_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,2,3,8] [] [] t49954 = true := by
  decide +kernel
def t49953 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t49953_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,8,2,3,0] [] [] t49953 = true := by
  decide +kernel
def t49952 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e6122082),(834,p 0x15294914a41320e6122082)] [])
theorem t49952_ok : checkTreeNode 11 72 9 [1,0,6,8,4,7,0,2,3,0] [] [] t49952 = true := by
  decide +kernel
def t49951 : CertTree := (.dual 10004 [(455,p 0xa94a48a520a92730939468c41852082902),(2727,p 0x15294914a40839c2908)] [])
theorem t49951_ok : checkTreeNode 11 72 9 [1,8,6,0,4,7,0,2,3,0] [] [] t49951 = true := by
  decide +kernel
def t49950 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49950_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,2,3,0] [8] [] t49950 = true := by
  decide +kernel
def t49949 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t49949_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,2,3,8] [] [] t49949 = true := by
  decide +kernel
def t49948 : CertTree := (.dual 10002 [(149,p 0x15294914a40a51c992628f2c518828c2),(150,p 0x15294914a40a51c88e628d2c418820c2),(2537,p 0xa94a48a52078c628b1c318818c2),(1194,p 0xa5282908)] [])
theorem t49948_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,8,2,3,0] [] [] t49948 = true := by
  decide +kernel
def t49947 : CertTree := (.branch false t83982 [(2,t83983),(3,t83984),(6,t83985),(9,t83986)])
theorem t49947_ok : checkTreeNode 11 72 9 [1,6,0,0,4,8,0,2,3,0] [] [] t49947 = true := by
  dsimp only [t49947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83982_ok,t83983_ok,t83984_ok,t83985_ok,t83986_ok]
  decide +kernel
def t49946 : CertTree := (.branch false t83977 [(2,t83978),(5,t83979),(6,t83980),(9,t83981)])
theorem t49946_ok : checkTreeNode 11 72 9 [1,6,0,8,4,0,0,2,3,0] [] [] t49946 = true := by
  dsimp only [t49946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83977_ok,t83978_ok,t83979_ok,t83980_ok,t83981_ok]
  decide +kernel
def t49945 : CertTree := (.dual 10004 [(455,p 0x15294914a4154c931468c41852082902),(2727,p 0x15294914a4113463142908)] [])
theorem t49945_ok : checkTreeNode 11 72 9 [1,6,8,0,4,0,0,2,3,0] [] [] t49945 = true := by
  decide +kernel
def t49944 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t49944_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,0,2,3,0] [8] [] t49944 = true := by
  decide +kernel
def t25545 : CertTree := (.conflictDup 6 8 8 10)
theorem t25545_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,7,2,3,6] [] [] t25545 = true := by
  decide +kernel
def t25544 : CertTree := (.conflictDup 4 6 7 10)
theorem t25544_ok : checkTreeNode 11 72 8 [1,0,0,0,4,7,0,2,3,6] [] [] t25544 = true := by
  decide +kernel
def t25543 : CertTree := (.conflictDup 3 5 7 10)
theorem t25543_ok : checkTreeNode 11 72 8 [1,0,0,7,4,0,0,2,3,6] [] [] t25543 = true := by
  decide +kernel
def t25542 : CertTree := (.branch false t49966 [(1,t49967),(3,t49968),(5,t49969),(6,t49970)])
theorem t25542_ok : checkTreeNode 11 72 8 [1,0,7,0,4,0,0,2,3,6] [] [] t25542 = true := by
  dsimp only [t25542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49966_ok,t49967_ok,t49968_ok,t49969_ok,t49970_ok]
  decide +kernel
def t25541 : CertTree := (.dual 10000 [(2857,p 0x2668c628b1c318818c2),(1429,p 0x3cd18c51618c6),(1428,p 0x63182108)] [])
theorem t25541_ok : checkTreeNode 11 72 8 [1,7,0,0,4,0,0,2,3,6] [] [] t25541 = true := by
  decide +kernel
def t25540 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25540_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,0,2,3,6] [7] [] t25540 = true := by
  decide +kernel
def t25539 : CertTree := (.conflictDup 4 6 8 10)
theorem t25539_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,2,3,7] [] [] t25539 = true := by
  decide +kernel
def t25538 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t25538_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,7,2,3,0] [] [] t25538 = true := by
  decide +kernel
def t25537 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t25537_ok : checkTreeNode 11 72 8 [1,0,0,7,4,6,0,2,3,0] [] [] t25537 = true := by
  decide +kernel
def t25536 : CertTree := (.branch false t49961 [(1,t49962),(3,t49963),(6,t49964),(9,t49965)])
theorem t25536_ok : checkTreeNode 11 72 8 [1,0,7,0,4,6,0,2,3,0] [] [] t25536 = true := by
  dsimp only [t25536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49961_ok,t49962_ok,t49963_ok,t49964_ok,t49965_ok]
  decide +kernel
def t25535 : CertTree := (.advance 0 2 t49960)
theorem t25535_ok : checkTreeNode 11 72 8 [1,7,0,0,4,6,0,2,3,0] [] [] t25535 = true := by
  dsimp only [t25535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49960_ok]
  decide +kernel
def t25534 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t25534_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,2,3,0] [7] [] t25534 = true := by
  decide +kernel
def t25533 : CertTree := (.conflictDup 3 5 8 10)
theorem t25533_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,2,3,7] [] [] t25533 = true := by
  decide +kernel
def t25532 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c99262883105962882),(1,p 0x15294914a40a51c99062873105962882),(2,p 0x54a52438a1082)] [])
theorem t25532_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,7,2,3,0] [] [] t25532 = true := by
  decide +kernel
def t25531 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t25531_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,0,2,3,0] [] [] t25531 = true := by
  decide +kernel
def t25530 : CertTree := (.dual 16 [(1,p 0x15294914a4154c9314318818c3162882),(2,p 0x54a52452904cd18c50e1082),(1,p 0x15294914a40d18c50a1082),(3,p 0x5294)] [])
theorem t25530_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,0,2,3,0] [] [] t25530 = true := by
  decide +kernel
def t25529 : CertTree := (.dual 9999 [(270,p 0x15294914a4154c9314398834518828c2),(1081,p 0x15294914a41334631431882c318818c2),(1892,p 0x15294914a41134631418c6)] [])
theorem t25529_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,0,2,3,0] [] [] t25529 = true := by
  decide +kernel
def t25528 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t25528_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,2,3,0] [7] [] t25528 = true := by
  decide +kernel
def t25527 : CertTree := (.branch false t49955 [(1,t49956),(3,t49957),(5,t49958),(6,t49959)])
theorem t25527_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,2,3,7] [] [] t25527 = true := by
  dsimp only [t25527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49955_ok,t49956_ok,t49957_ok,t49958_ok,t49959_ok]
  decide +kernel
def t25526 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t25526_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,7,2,3,0] [] [] t25526 = true := by
  decide +kernel
def t25525 : CertTree := (.branch false t49950 [(1,t49951),(3,t49952),(6,t49953),(9,t49954)])
theorem t25525_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,0,2,3,0] [] [] t25525 = true := by
  dsimp only [t25525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49950_ok,t49951_ok,t49952_ok,t49953_ok,t49954_ok]
  decide +kernel
def t25524 : CertTree := (.dual 16 [(1,p 0x15294914a4154c9314318818c3162882),(2,p 0x54a52452904cd18c50e1082),(1,p 0x15294914a40d18c50a1082),(3,p 0x5294)] [])
theorem t25524_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,0,2,3,0] [] [] t25524 = true := by
  decide +kernel
def t25523 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t25523_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,0,2,3,0] [] [] t25523 = true := by
  decide +kernel
def t25522 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t25522_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,2,3,0] [7] [] t25522 = true := by
  decide +kernel
def t25521 : CertTree := (.branch false t49944 [(2,t49945),(3,t49946),(5,t49947),(6,t49948),(9,t49949)])
theorem t25521_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,0,2,3,0] [] [] t25521 = true := by
  dsimp only [t25521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49944_ok,t49945_ok,t49946_ok,t49947_ok,t49948_ok,t49949_ok]
  decide +kernel
def t10358 : CertTree := (.branch false t25540 [(1,t25541),(2,t25542),(3,t25543),(5,t25544),(6,t25545)])
theorem t10358_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,2,3,6] [] [] t10358 = true := by
  dsimp only [t10358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25540_ok,t25541_ok,t25542_ok,t25543_ok,t25544_ok,t25545_ok]
  decide +kernel
def t10357 : CertTree := (.dual 16 [(1,p 0x2a5292294814a39324c51a6962882),(2,p 0x15294914a40d18c51638e1082),(1,p 0x15294914a40d18c51638a1082),(1,p 0xa52818c6),(2,p 0x5294)] [])
theorem t10357_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,6,2,3,0] [] [] t10357 = true := by
  decide +kernel
def t10356 : CertTree := (.branch false t25534 [(1,t25535),(2,t25536),(3,t25537),(6,t25538),(9,t25539)])
theorem t10356_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,0,2,3,0] [] [] t10356 = true := by
  dsimp only [t10356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25534_ok,t25535_ok,t25536_ok,t25537_ok,t25538_ok,t25539_ok]
  decide +kernel
def t10355 : CertTree := (.branch false t25528 [(1,t25529),(2,t25530),(5,t25531),(6,t25532),(9,t25533)])
theorem t10355_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,0,2,3,0] [] [] t10355 = true := by
  dsimp only [t10355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25528_ok,t25529_ok,t25530_ok,t25531_ok,t25532_ok,t25533_ok]
  decide +kernel
def t10354 : CertTree := (.branch false t25522 [(1,t25523),(3,t25524),(5,t25525),(6,t25526),(9,t25527)])
theorem t10354_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,0,2,3,0] [] [] t10354 = true := by
  dsimp only [t10354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25522_ok,t25523_ok,t25524_ok,t25525_ok,t25526_ok,t25527_ok]
  decide +kernel
def t10353 : CertTree := (.advance 0 2 t25521)
theorem t10353_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,0,2,3,0] [] [] t10353 = true := by
  dsimp only [t10353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25521_ok]
  decide +kernel
def t10352 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t10352_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,2,3,0] [6] [] t10352 = true := by
  decide +kernel
def t3258 : CertTree := (.branch false t10352 [(1,t10353),(2,t10354),(3,t10355),(5,t10356),(6,t10357),(9,t10358)])
theorem t3258_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,0,2,3,0] [] [] t3258 = true := by
  dsimp only [t3258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10352_ok,t10353_ok,t10354_ok,t10355_ok,t10356_ok,t10357_ok,t10358_ok]
  decide +kernel
def t721 : CertTree := (.advance 7 9 t3258)
theorem t721_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,0,2,3,0] [] [] t721 = true := by
  dsimp only [t721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3258_ok]
  decide +kernel
end Pure11L72
