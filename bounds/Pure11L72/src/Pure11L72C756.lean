import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226959 : CertTree := (.conflictDup 1 3 7 9)
theorem t226959_ok : checkTreeNode 11 72 16 [1,4,15,3,8,6,10,12,7,2] [13] [] t226959 = true := by
  decide +kernel
def t226958 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226958_ok : checkTreeNode 11 72 16 [1,4,0,3,8,6,10,12,7,2] [15,13] [] t226958 = true := by
  decide +kernel
def t226957 : CertTree := (.conflictDup 1 4 7 10)
theorem t226957_ok : checkTreeNode 11 72 16 [1,4,15,3,8,6,10,13,7,2] [12] [] t226957 = true := by
  decide +kernel
def t226956 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226956_ok : checkTreeNode 11 72 16 [1,4,0,3,8,6,10,13,7,2] [15,12] [] t226956 = true := by
  decide +kernel
def t226955 : CertTree := (.conflictDup 1 3 7 10)
theorem t226955_ok : checkTreeNode 11 72 16 [1,4,15,3,7,6,12,8,9,2] [14] [] t226955 = true := by
  decide +kernel
def t226954 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226954_ok : checkTreeNode 11 72 16 [1,4,0,3,7,6,12,8,9,2] [15,14] [] t226954 = true := by
  decide +kernel
def t226953 : CertTree := (.conflictDup 1 3 7 10)
theorem t226953_ok : checkTreeNode 11 72 16 [1,4,15,3,7,6,14,8,9,2] [12] [] t226953 = true := by
  decide +kernel
def t226952 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226952_ok : checkTreeNode 11 72 16 [1,4,0,3,7,6,14,8,9,2] [15,12] [] t226952 = true := by
  decide +kernel
def t226951 : CertTree := (.conflictDup 1 4 7 10)
theorem t226951_ok : checkTreeNode 11 72 16 [1,4,15,3,6,7,11,12,8,2] [14] [] t226951 = true := by
  decide +kernel
def t226950 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226950_ok : checkTreeNode 11 72 16 [1,4,0,3,6,7,11,12,8,2] [15,14] [] t226950 = true := by
  decide +kernel
def t222809 : CertTree := (.conflictDup 2 4 7 10)
theorem t222809_ok : checkTreeNode 11 72 15 [1,4,14,3,10,6,12,8,7,2] [11] [] t222809 = true := by
  decide +kernel
def t222808 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222808_ok : checkTreeNode 11 72 15 [1,4,0,3,10,6,12,8,7,2] [14,11] [] t222808 = true := by
  decide +kernel
def t222807 : CertTree := (.branch false t226958 [(2,t226959)])
theorem t222807_ok : checkTreeNode 11 72 15 [1,4,0,3,8,6,10,12,7,2] [13] [] t222807 = true := by
  dsimp only [t222807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226958_ok,t226959_ok]
  decide +kernel
def t222806 : CertTree := (.branch false t226956 [(2,t226957)])
theorem t222806_ok : checkTreeNode 11 72 15 [1,4,0,3,8,6,10,13,7,2] [12] [] t222806 = true := by
  dsimp only [t222806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226956_ok,t226957_ok]
  decide +kernel
def t222805 : CertTree := (.conflictDup 4 7 7 9)
theorem t222805_ok : checkTreeNode 11 72 15 [1,4,0,3,9,6,7,14,8,2] [11] [] t222805 = true := by
  decide +kernel
def t222804 : CertTree := (.conflictDup 0 4 4 7)
theorem t222804_ok : checkTreeNode 11 72 15 [1,4,14,3,9,6,7,0,8,2] [11] [] t222804 = true := by
  decide +kernel
def t222803 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222803_ok : checkTreeNode 11 72 15 [1,4,0,3,9,6,7,0,8,2] [14,11] [] t222803 = true := by
  decide +kernel
def t222802 : CertTree := (.conflictDup 0 3 7 10)
theorem t222802_ok : checkTreeNode 11 72 15 [1,4,14,3,7,6,12,8,9,2] [] [] t222802 = true := by
  decide +kernel
def t222801 : CertTree := (.branch false t226954 [(2,t226955)])
theorem t222801_ok : checkTreeNode 11 72 15 [1,4,0,3,7,6,12,8,9,2] [14] [] t222801 = true := by
  dsimp only [t222801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226954_ok,t226955_ok]
  decide +kernel
def t222800 : CertTree := (.branch false t226952 [(2,t226953)])
theorem t222800_ok : checkTreeNode 11 72 15 [1,4,0,3,7,6,14,8,9,2] [12] [] t222800 = true := by
  dsimp only [t222800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226952_ok,t226953_ok]
  decide +kernel
def t222799 : CertTree := (.conflictDup 0 3 7 10)
theorem t222799_ok : checkTreeNode 11 72 15 [1,4,14,3,7,6,0,8,9,2] [12] [] t222799 = true := by
  decide +kernel
def t222798 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222798_ok : checkTreeNode 11 72 15 [1,4,0,3,7,6,0,8,9,2] [14,12] [] t222798 = true := by
  decide +kernel
def t222797 : CertTree := (.conflictDup 2 4 7 10)
theorem t222797_ok : checkTreeNode 11 72 15 [1,4,14,3,6,13,11,7,8,2] [12] [] t222797 = true := by
  decide +kernel
def t222796 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222796_ok : checkTreeNode 11 72 15 [1,4,0,3,6,13,11,7,8,2] [14,12] [] t222796 = true := by
  decide +kernel
def t222795 : CertTree := (.conflictDup 0 4 7 10)
theorem t222795_ok : checkTreeNode 11 72 15 [1,4,14,3,6,7,11,12,8,2] [] [] t222795 = true := by
  decide +kernel
def t222794 : CertTree := (.branch false t226950 [(2,t226951)])
theorem t222794_ok : checkTreeNode 11 72 15 [1,4,0,3,6,7,11,12,8,2] [14] [] t222794 = true := by
  dsimp only [t222794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226950_ok,t226951_ok]
  decide +kernel
def t213101 : CertTree := (.branch false t222808 [(2,t222809)])
theorem t213101_ok : checkTreeNode 11 72 14 [1,4,0,3,10,6,12,8,7,2] [11] [] t213101 = true := by
  dsimp only [t213101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222808_ok,t222809_ok]
  decide +kernel
def t213100 : CertTree := (.conflictDup 0 4 7 10)
theorem t213100_ok : checkTreeNode 11 72 14 [1,4,13,3,8,6,10,12,7,2] [] [] t213100 = true := by
  decide +kernel
def t213099 : CertTree := (.advance 4 6 t222807)
theorem t213099_ok : checkTreeNode 11 72 14 [1,4,0,3,8,6,10,12,7,2] [13] [] t213099 = true := by
  dsimp only [t213099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222807_ok]
  decide +kernel
def t213098 : CertTree := (.advance 4 6 t222806)
theorem t213098_ok : checkTreeNode 11 72 14 [1,4,0,3,8,6,10,13,7,2] [12] [] t213098 = true := by
  dsimp only [t213098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222806_ok]
  decide +kernel
def t213097 : CertTree := (.conflictDup 2 4 5 7)
theorem t213097_ok : checkTreeNode 11 72 14 [1,4,13,3,8,6,10,0,7,2] [12] [] t213097 = true := by
  decide +kernel
def t213096 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213096_ok : checkTreeNode 11 72 14 [1,4,0,3,8,6,10,0,7,2] [13,12] [] t213096 = true := by
  decide +kernel
def t213095 : CertTree := (.branch false t222803 [(2,t222804),(7,t222805)])
theorem t213095_ok : checkTreeNode 11 72 14 [1,4,0,3,9,6,7,0,8,2] [11] [] t213095 = true := by
  dsimp only [t213095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222803_ok,t222804_ok,t222805_ok]
  decide +kernel
def t213094 : CertTree := (.branch false t222801 [(2,t222802)])
theorem t213094_ok : checkTreeNode 11 72 14 [1,4,0,3,7,6,12,8,9,2] [] [] t213094 = true := by
  dsimp only [t213094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222801_ok,t222802_ok]
  decide +kernel
def t213093 : CertTree := (.branch false t222798 [(2,t222799),(6,t222800)])
theorem t213093_ok : checkTreeNode 11 72 14 [1,4,0,3,7,6,0,8,9,2] [12] [] t213093 = true := by
  dsimp only [t213093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222798_ok,t222799_ok,t222800_ok]
  decide +kernel
def t213092 : CertTree := (.branch false t222796 [(2,t222797)])
theorem t213092_ok : checkTreeNode 11 72 14 [1,4,0,3,6,13,11,7,8,2] [12] [] t213092 = true := by
  dsimp only [t213092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222796_ok,t222797_ok]
  decide +kernel
def t213091 : CertTree := (.conflictDup 1 3 7 10)
theorem t213091_ok : checkTreeNode 11 72 14 [1,4,13,3,6,0,11,7,8,2] [12] [] t213091 = true := by
  decide +kernel
def t213090 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213090_ok : checkTreeNode 11 72 14 [1,4,0,3,6,0,11,7,8,2] [13,12] [] t213090 = true := by
  decide +kernel
def t213089 : CertTree := (.branch false t222794 [(2,t222795)])
theorem t213089_ok : checkTreeNode 11 72 14 [1,4,0,3,6,7,11,12,8,2] [] [] t213089 = true := by
  dsimp only [t213089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222794_ok,t222795_ok]
  decide +kernel
def t193984 : CertTree := (.conflictDup 3 5 7 9)
theorem t193984_ok : checkTreeNode 11 72 13 [1,4,0,3,12,6,10,8,7,2] [11] [] t193984 = true := by
  decide +kernel
def t193983 : CertTree := (.conflictDup 0 3 7 10)
theorem t193983_ok : checkTreeNode 11 72 13 [1,4,12,3,0,6,10,8,7,2] [11] [] t193983 = true := by
  decide +kernel
def t193982 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193982_ok : checkTreeNode 11 72 13 [1,4,0,3,0,6,10,8,7,2] [12,11] [] t193982 = true := by
  decide +kernel
def t193981 : CertTree := (.advance 3 5 t213101)
theorem t193981_ok : checkTreeNode 11 72 13 [1,4,0,3,10,6,12,8,7,2] [11] [] t193981 = true := by
  dsimp only [t193981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213101_ok]
  decide +kernel
def t193980 : CertTree := (.conflictDup 0 3 7 10)
theorem t193980_ok : checkTreeNode 11 72 13 [1,4,12,3,10,6,0,8,7,2] [11] [] t193980 = true := by
  decide +kernel
def t193979 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193979_ok : checkTreeNode 11 72 13 [1,4,0,3,10,6,0,8,7,2] [12,11] [] t193979 = true := by
  decide +kernel
def t193978 : CertTree := (.conflictDup 4 6 6 8)
theorem t193978_ok : checkTreeNode 11 72 13 [1,4,0,3,12,6,8,10,7,2] [11] [] t193978 = true := by
  decide +kernel
def t193977 : CertTree := (.conflictDup 1 4 7 10)
theorem t193977_ok : checkTreeNode 11 72 13 [1,4,12,3,0,6,8,10,7,2] [11] [] t193977 = true := by
  decide +kernel
def t193976 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193976_ok : checkTreeNode 11 72 13 [1,4,0,3,0,6,8,10,7,2] [12,11] [] t193976 = true := by
  decide +kernel
def t193975 : CertTree := (.conflictDup 3 6 7 9)
theorem t193975_ok : checkTreeNode 11 72 13 [1,4,0,3,10,6,8,12,7,2] [11] [] t193975 = true := by
  decide +kernel
def t193974 : CertTree := (.conflictDup 1 3 4 6)
theorem t193974_ok : checkTreeNode 11 72 13 [1,4,12,3,10,6,8,0,7,2] [11] [] t193974 = true := by
  decide +kernel
def t193973 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193973_ok : checkTreeNode 11 72 13 [1,4,0,3,10,6,8,0,7,2] [12,11] [] t193973 = true := by
  decide +kernel
def t193972 : CertTree := (.conflictDup 4 6 7 9)
theorem t193972_ok : checkTreeNode 11 72 13 [1,4,0,3,12,6,8,11,7,2] [10] [] t193972 = true := by
  decide +kernel
def t193971 : CertTree := (.conflictDup 0 4 7 10)
theorem t193971_ok : checkTreeNode 11 72 13 [1,4,12,3,0,6,8,11,7,2] [10] [] t193971 = true := by
  decide +kernel
def t193970 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193970_ok : checkTreeNode 11 72 13 [1,4,0,3,0,6,8,11,7,2] [12,10] [] t193970 = true := by
  decide +kernel
def t193969 : CertTree := (.branch false t213099 [(2,t213100)])
theorem t193969_ok : checkTreeNode 11 72 13 [1,4,0,3,8,6,10,12,7,2] [] [] t193969 = true := by
  dsimp only [t193969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213099_ok,t213100_ok]
  decide +kernel
def t193968 : CertTree := (.conflictDup 1 3 5 7)
theorem t193968_ok : checkTreeNode 11 72 13 [1,4,12,3,8,6,10,0,7,2] [] [] t193968 = true := by
  decide +kernel
def t193967 : CertTree := (.branch false t213096 [(2,t213097),(7,t213098)])
theorem t193967_ok : checkTreeNode 11 72 13 [1,4,0,3,8,6,10,0,7,2] [12] [] t193967 = true := by
  dsimp only [t193967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213096_ok,t213097_ok,t213098_ok]
  decide +kernel
def t193966 : CertTree := (.advance 5 7 t213095)
theorem t193966_ok : checkTreeNode 11 72 13 [1,4,0,3,9,6,7,0,8,2] [11] [] t193966 = true := by
  dsimp only [t193966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213095_ok]
  decide +kernel
def t193965 : CertTree := (.advance 4 6 t213094)
theorem t193965_ok : checkTreeNode 11 72 13 [1,4,0,3,7,6,12,8,9,2] [] [] t193965 = true := by
  dsimp only [t193965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213094_ok]
  decide +kernel
def t193964 : CertTree := (.conflictDup 1 4 7 10)
theorem t193964_ok : checkTreeNode 11 72 13 [1,4,12,3,7,6,0,8,9,2] [] [] t193964 = true := by
  decide +kernel
def t193963 : CertTree := (.advance 4 6 t213093)
theorem t193963_ok : checkTreeNode 11 72 13 [1,4,0,3,7,6,0,8,9,2] [12] [] t193963 = true := by
  dsimp only [t193963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213093_ok]
  decide +kernel
def t193962 : CertTree := (.conflictDup 4 7 7 9)
theorem t193962_ok : checkTreeNode 11 72 13 [1,4,0,3,7,6,8,12,9,2] [] [] t193962 = true := by
  decide +kernel
def t193961 : CertTree := (.conflictDup 1 3 3 6)
theorem t193961_ok : checkTreeNode 11 72 13 [1,4,12,3,7,6,8,0,9,2] [] [] t193961 = true := by
  decide +kernel
def t193960 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t193960_ok : checkTreeNode 11 72 13 [1,4,0,3,7,6,8,0,9,2] [12] [] t193960 = true := by
  decide +kernel
def t193959 : CertTree := (.conflictDup 4 6 6 8)
theorem t193959_ok : checkTreeNode 11 72 13 [1,4,0,3,6,12,11,7,8,2] [] [] t193959 = true := by
  decide +kernel
def t193958 : CertTree := (.conflictDup 0 3 7 10)
theorem t193958_ok : checkTreeNode 11 72 13 [1,4,12,3,6,0,11,7,8,2] [] [] t193958 = true := by
  decide +kernel
def t193957 : CertTree := (.branch false t213090 [(2,t213091),(5,t213092)])
theorem t193957_ok : checkTreeNode 11 72 13 [1,4,0,3,6,0,11,7,8,2] [12] [] t193957 = true := by
  dsimp only [t193957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213090_ok,t213091_ok,t213092_ok]
  decide +kernel
def t193956 : CertTree := (.conflictDup 3 6 7 10)
theorem t193956_ok : checkTreeNode 11 72 13 [1,4,0,3,6,12,7,11,8,2] [] [] t193956 = true := by
  decide +kernel
def t193955 : CertTree := (.conflictDup 2 5 7 10)
theorem t193955_ok : checkTreeNode 11 72 13 [1,4,12,3,6,0,7,11,8,2] [] [] t193955 = true := by
  decide +kernel
def t193954 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t193954_ok : checkTreeNode 11 72 13 [1,4,0,3,6,0,7,11,8,2] [12] [] t193954 = true := by
  decide +kernel
def t193953 : CertTree := (.conflictDup 3 6 7 9)
theorem t193953_ok : checkTreeNode 11 72 13 [1,4,0,3,6,11,7,12,8,2] [] [] t193953 = true := by
  decide +kernel
def t193952 : CertTree := (.conflictDup 0 3 4 6)
theorem t193952_ok : checkTreeNode 11 72 13 [1,4,12,3,6,11,7,0,8,2] [] [] t193952 = true := by
  decide +kernel
def t193951 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t193951_ok : checkTreeNode 11 72 13 [1,4,0,3,6,11,7,0,8,2] [12] [] t193951 = true := by
  decide +kernel
def t193950 : CertTree := (.conflictDup 2 5 7 9)
theorem t193950_ok : checkTreeNode 11 72 13 [1,4,11,3,6,0,7,12,8,2] [] [] t193950 = true := by
  decide +kernel
def t193949 : CertTree := (.conflictDup 0 4 5 7)
theorem t193949_ok : checkTreeNode 11 72 13 [1,4,11,3,6,12,7,0,8,2] [] [] t193949 = true := by
  decide +kernel
def t193948 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193948_ok : checkTreeNode 11 72 13 [1,4,11,3,6,0,7,0,8,2] [12] [] t193948 = true := by
  decide +kernel
def t193947 : CertTree := (.conflictDup 5 7 7 9)
theorem t193947_ok : checkTreeNode 11 72 13 [1,4,0,3,6,7,12,11,8,2] [] [] t193947 = true := by
  decide +kernel
def t193946 : CertTree := (.conflictDup 2 5 7 10)
theorem t193946_ok : checkTreeNode 11 72 13 [1,4,12,3,6,7,0,11,8,2] [] [] t193946 = true := by
  decide +kernel
def t193945 : CertTree := (.dual 10 [(1,p 0x88e730739439c834518828c2),(5,p 0x39ce)] [])
theorem t193945_ok : checkTreeNode 11 72 13 [1,4,0,3,6,7,0,11,8,2] [12] [] t193945 = true := by
  decide +kernel
def t193944 : CertTree := (.advance 4 6 t213089)
theorem t193944_ok : checkTreeNode 11 72 13 [1,4,0,3,6,7,11,12,8,2] [] [] t193944 = true := by
  dsimp only [t193944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213089_ok]
  decide +kernel
def t193943 : CertTree := (.conflictDup 1 3 3 6)
theorem t193943_ok : checkTreeNode 11 72 13 [1,4,12,3,6,7,11,0,8,2] [] [] t193943 = true := by
  decide +kernel
def t193942 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t193942_ok : checkTreeNode 11 72 13 [1,4,0,3,6,7,11,0,8,2] [12] [] t193942 = true := by
  decide +kernel
def t165009 : CertTree := (.conflictDup 4 6 7 10)
theorem t165009_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,10,8,7,2] [] [] t165009 = true := by
  decide +kernel
def t165008 : CertTree := (.conflictDup 1 3 7 9)
theorem t165008_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,10,8,7,2] [] [] t165008 = true := by
  decide +kernel
def t165007 : CertTree := (.branch false t193982 [(2,t193983),(4,t193984)])
theorem t165007_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,10,8,7,2] [11] [] t165007 = true := by
  dsimp only [t165007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193982_ok,t193983_ok,t193984_ok]
  decide +kernel
def t165006 : CertTree := (.conflictDup 5 7 7 10)
theorem t165006_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,11,8,7,2] [] [] t165006 = true := by
  decide +kernel
def t165005 : CertTree := (.conflictDup 1 3 7 9)
theorem t165005_ok : checkTreeNode 11 72 12 [1,4,11,3,10,6,0,8,7,2] [] [] t165005 = true := by
  decide +kernel
def t165004 : CertTree := (.branch false t193979 [(2,t193980),(6,t193981)])
theorem t165004_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,0,8,7,2] [11] [] t165004 = true := by
  dsimp only [t165004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193979_ok,t193980_ok,t193981_ok]
  decide +kernel
def t165003 : CertTree := (.conflictDup 5 7 7 10)
theorem t165003_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,11,8,7,2] [10] [] t165003 = true := by
  decide +kernel
def t165002 : CertTree := (.conflictDup 4 6 7 10)
theorem t165002_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,0,8,7,2] [10] [] t165002 = true := by
  decide +kernel
def t165001 : CertTree := (.conflictDup 1 3 7 9)
theorem t165001_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,0,8,7,2] [10] [] t165001 = true := by
  decide +kernel
def t165000 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165000_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,0,8,7,2] [11,10] [] t165000 = true := by
  decide +kernel
def t164999 : CertTree := (.conflictDup 4 6 7 9)
theorem t164999_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,8,10,7,2] [] [] t164999 = true := by
  decide +kernel
def t164998 : CertTree := (.conflictDup 0 4 7 10)
theorem t164998_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,8,10,7,2] [] [] t164998 = true := by
  decide +kernel
def t164997 : CertTree := (.branch false t193976 [(2,t193977),(4,t193978)])
theorem t164997_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,8,10,7,2] [11] [] t164997 = true := by
  dsimp only [t164997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193976_ok,t193977_ok,t193978_ok]
  decide +kernel
def t164996 : CertTree := (.conflictDup 3 6 6 8)
theorem t164996_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,8,11,7,2] [] [] t164996 = true := by
  decide +kernel
def t164995 : CertTree := (.conflictDup 2 4 5 7)
theorem t164995_ok : checkTreeNode 11 72 12 [1,4,11,3,10,6,8,0,7,2] [] [] t164995 = true := by
  decide +kernel
def t164994 : CertTree := (.branch false t193973 [(2,t193974),(7,t193975)])
theorem t164994_ok : checkTreeNode 11 72 12 [1,4,0,3,10,6,8,0,7,2] [11] [] t164994 = true := by
  dsimp only [t164994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193973_ok,t193974_ok,t193975_ok]
  decide +kernel
def t164993 : CertTree := (.branch false t193970 [(2,t193971),(4,t193972)])
theorem t164993_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,8,11,7,2] [10] [] t164993 = true := by
  dsimp only [t164993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193970_ok,t193971_ok,t193972_ok]
  decide +kernel
def t164992 : CertTree := (.conflictDup 3 5 5 7)
theorem t164992_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,8,0,7,2] [10] [] t164992 = true := by
  decide +kernel
def t164991 : CertTree := (.conflictDup 2 4 5 7)
theorem t164991_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,8,0,7,2] [10] [] t164991 = true := by
  decide +kernel
def t164990 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164990_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,8,0,7,2] [11,10] [] t164990 = true := by
  decide +kernel
def t164989 : CertTree := (.branch false t193967 [(2,t193968),(7,t193969)])
theorem t164989_ok : checkTreeNode 11 72 12 [1,4,0,3,8,6,10,0,7,2] [] [] t164989 = true := by
  dsimp only [t164989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193967_ok,t193968_ok,t193969_ok]
  decide +kernel
def t164988 : CertTree := (.conflictDup 5 7 7 10)
theorem t164988_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,11,7,8,2] [9] [] t164988 = true := by
  decide +kernel
def t164987 : CertTree := (.conflictDup 4 6 7 10)
theorem t164987_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,0,7,8,2] [9] [] t164987 = true := by
  decide +kernel
def t164986 : CertTree := (.conflictDup 1 3 7 9)
theorem t164986_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,0,7,8,2] [9] [] t164986 = true := by
  decide +kernel
def t164985 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164985_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,0,7,8,2] [11,9] [] t164985 = true := by
  decide +kernel
def t164984 : CertTree := (.conflictDup 4 6 7 9)
theorem t164984_ok : checkTreeNode 11 72 12 [1,4,0,3,11,6,7,9,8,2] [] [] t164984 = true := by
  decide +kernel
def t164983 : CertTree := (.conflictDup 0 4 7 10)
theorem t164983_ok : checkTreeNode 11 72 12 [1,4,11,3,0,6,7,9,8,2] [] [] t164983 = true := by
  decide +kernel
def t164982 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t164982_ok : checkTreeNode 11 72 12 [1,4,0,3,0,6,7,9,8,2] [11] [] t164982 = true := by
  decide +kernel
def t164981 : CertTree := (.conflictDup 3 6 6 8)
theorem t164981_ok : checkTreeNode 11 72 12 [1,4,0,3,9,6,7,11,8,2] [] [] t164981 = true := by
  decide +kernel
def t164980 : CertTree := (.conflictDup 1 3 4 6)
theorem t164980_ok : checkTreeNode 11 72 12 [1,4,11,3,9,6,7,0,8,2] [] [] t164980 = true := by
  decide +kernel
def t164979 : CertTree := (.advance 3 5 t193966)
theorem t164979_ok : checkTreeNode 11 72 12 [1,4,0,3,9,6,7,0,8,2] [11] [] t164979 = true := by
  dsimp only [t164979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193966_ok]
  decide +kernel
def t164978 : CertTree := (.branch false t193963 [(2,t193964),(6,t193965)])
theorem t164978_ok : checkTreeNode 11 72 12 [1,4,0,3,7,6,0,8,9,2] [] [] t164978 = true := by
  dsimp only [t164978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193963_ok,t193964_ok,t193965_ok]
  decide +kernel
def t164977 : CertTree := (.conflictDup 4 6 8 10)
theorem t164977_ok : checkTreeNode 11 72 12 [1,4,0,3,7,6,9,8,11,2] [] [] t164977 = true := by
  decide +kernel
def t164976 : CertTree := (.conflictDup 1 3 5 7)
theorem t164976_ok : checkTreeNode 11 72 12 [1,4,11,3,7,6,9,8,0,2] [] [] t164976 = true := by
  decide +kernel
def t164975 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t164975_ok : checkTreeNode 11 72 12 [1,4,0,3,7,6,9,8,0,2] [11] [] t164975 = true := by
  decide +kernel
def t164974 : CertTree := (.branch false t193960 [(2,t193961),(7,t193962)])
theorem t164974_ok : checkTreeNode 11 72 12 [1,4,0,3,7,6,8,0,9,2] [] [] t164974 = true := by
  dsimp only [t164974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193960_ok,t193961_ok,t193962_ok]
  decide +kernel
def t164973 : CertTree := (.conflictDup 4 6 8 10)
theorem t164973_ok : checkTreeNode 11 72 12 [1,4,0,3,7,6,8,9,11,2] [] [] t164973 = true := by
  decide +kernel
def t164972 : CertTree := (.conflictDup 2 4 5 7)
theorem t164972_ok : checkTreeNode 11 72 12 [1,4,11,3,7,6,8,9,0,2] [] [] t164972 = true := by
  decide +kernel
def t164971 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t164971_ok : checkTreeNode 11 72 12 [1,4,0,3,7,6,8,9,0,2] [11] [] t164971 = true := by
  decide +kernel
def t164970 : CertTree := (.branch false t193957 [(2,t193958),(5,t193959)])
theorem t164970_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,11,7,8,2] [] [] t164970 = true := by
  dsimp only [t164970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193957_ok,t193958_ok,t193959_ok]
  decide +kernel
def t164969 : CertTree := (.conflictDup 4 6 7 10)
theorem t164969_ok : checkTreeNode 11 72 12 [1,4,0,3,6,11,0,7,8,2] [] [] t164969 = true := by
  decide +kernel
def t164968 : CertTree := (.conflictDup 1 3 7 9)
theorem t164968_ok : checkTreeNode 11 72 12 [1,4,11,3,6,0,0,7,8,2] [] [] t164968 = true := by
  decide +kernel
def t164967 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t164967_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,0,7,8,2] [11] [] t164967 = true := by
  decide +kernel
def t164966 : CertTree := (.conflictDup 5 7 7 10)
theorem t164966_ok : checkTreeNode 11 72 12 [1,4,0,3,6,11,8,7,10,2] [] [] t164966 = true := by
  decide +kernel
def t164965 : CertTree := (.conflictDup 0 4 7 10)
theorem t164965_ok : checkTreeNode 11 72 12 [1,4,11,3,6,0,8,7,10,2] [] [] t164965 = true := by
  decide +kernel
def t164964 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t164964_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,8,7,10,2] [11] [] t164964 = true := by
  decide +kernel
def t164963 : CertTree := (.conflictDup 5 7 7 9)
theorem t164963_ok : checkTreeNode 11 72 12 [1,4,0,3,6,10,8,7,11,2] [] [] t164963 = true := by
  decide +kernel
def t164962 : CertTree := (.conflictDup 1 3 6 8)
theorem t164962_ok : checkTreeNode 11 72 12 [1,4,11,3,6,10,8,7,0,2] [] [] t164962 = true := by
  decide +kernel
def t164961 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t164961_ok : checkTreeNode 11 72 12 [1,4,0,3,6,10,8,7,0,2] [11] [] t164961 = true := by
  decide +kernel
def t164960 : CertTree := (.branch false t193954 [(2,t193955),(5,t193956)])
theorem t164960_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,7,11,8,2] [] [] t164960 = true := by
  dsimp only [t164960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193954_ok,t193955_ok,t193956_ok]
  decide +kernel
def t164959 : CertTree := (.branch false t193951 [(2,t193952),(7,t193953)])
theorem t164959_ok : checkTreeNode 11 72 12 [1,4,0,3,6,11,7,0,8,2] [] [] t164959 = true := by
  dsimp only [t164959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193951_ok,t193952_ok,t193953_ok]
  decide +kernel
def t164958 : CertTree := (.branch false t193948 [(5,t193949),(7,t193950)])
theorem t164958_ok : checkTreeNode 11 72 12 [1,4,11,3,6,0,7,0,8,2] [] [] t164958 = true := by
  dsimp only [t164958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193948_ok,t193949_ok,t193950_ok]
  decide +kernel
def t164957 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t164957_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,7,0,8,2] [11] [] t164957 = true := by
  decide +kernel
def t164956 : CertTree := (.conflictDup 3 6 7 10)
theorem t164956_ok : checkTreeNode 11 72 12 [1,4,0,3,6,11,7,8,10,2] [] [] t164956 = true := by
  decide +kernel
def t164955 : CertTree := (.conflictDup 2 5 7 10)
theorem t164955_ok : checkTreeNode 11 72 12 [1,4,11,3,6,0,7,8,10,2] [] [] t164955 = true := by
  decide +kernel
def t164954 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t164954_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,7,8,10,2] [11] [] t164954 = true := by
  decide +kernel
def t164953 : CertTree := (.conflictDup 3 6 7 9)
theorem t164953_ok : checkTreeNode 11 72 12 [1,4,0,3,6,10,7,8,11,2] [] [] t164953 = true := by
  decide +kernel
def t164952 : CertTree := (.conflictDup 1 3 6 8)
theorem t164952_ok : checkTreeNode 11 72 12 [1,4,11,3,6,10,7,8,0,2] [] [] t164952 = true := by
  decide +kernel
def t164951 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t164951_ok : checkTreeNode 11 72 12 [1,4,0,3,6,10,7,8,0,2] [11] [] t164951 = true := by
  decide +kernel
def t164950 : CertTree := (.conflictDup 4 7 7 9)
theorem t164950_ok : checkTreeNode 11 72 12 [1,4,0,3,6,8,7,11,10,2] [] [] t164950 = true := by
  decide +kernel
def t164949 : CertTree := (.conflictDup 1 3 5 7)
theorem t164949_ok : checkTreeNode 11 72 12 [1,4,11,3,6,8,7,0,10,2] [] [] t164949 = true := by
  decide +kernel
def t164948 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t164948_ok : checkTreeNode 11 72 12 [1,4,0,3,6,8,7,0,10,2] [11] [] t164948 = true := by
  decide +kernel
def t164947 : CertTree := (.branch false t193945 [(2,t193946),(6,t193947)])
theorem t164947_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,0,11,8,2] [] [] t164947 = true := by
  dsimp only [t164947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193945_ok,t193946_ok,t193947_ok]
  decide +kernel
def t164946 : CertTree := (.branch false t193942 [(2,t193943),(7,t193944)])
theorem t164946_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,11,0,8,2] [] [] t164946 = true := by
  dsimp only [t164946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193942_ok,t193943_ok,t193944_ok]
  decide +kernel
def t164945 : CertTree := (.conflictDup 0 3 3 6)
theorem t164945_ok : checkTreeNode 11 72 12 [1,4,11,3,6,7,0,0,8,2] [] [] t164945 = true := by
  decide +kernel
def t164944 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t164944_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,0,0,8,2] [11] [] t164944 = true := by
  decide +kernel
def t164943 : CertTree := (.conflictDup 5 7 7 9)
theorem t164943_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,11,8,10,2] [] [] t164943 = true := by
  decide +kernel
def t164942 : CertTree := (.conflictDup 2 5 7 10)
theorem t164942_ok : checkTreeNode 11 72 12 [1,4,11,3,6,7,0,8,10,2] [] [] t164942 = true := by
  decide +kernel
def t164941 : CertTree := (.dual 10002 [(370,p 0xa92730839441c834618830c2),(618,p 0xa90730739439c82c518828c2),(987,p 0x39ce)] [])
theorem t164941_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,0,8,10,2] [11] [] t164941 = true := by
  decide +kernel
def t164940 : CertTree := (.conflictDup 4 6 8 10)
theorem t164940_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,10,8,11,2] [] [] t164940 = true := by
  decide +kernel
def t164939 : CertTree := (.conflictDup 1 4 6 8)
theorem t164939_ok : checkTreeNode 11 72 12 [1,4,11,3,6,7,10,8,0,2] [] [] t164939 = true := by
  decide +kernel
def t164938 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t164938_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,10,8,0,2] [11] [] t164938 = true := by
  decide +kernel
def t164937 : CertTree := (.conflictDup 4 7 7 9)
theorem t164937_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,8,11,10,2] [] [] t164937 = true := by
  decide +kernel
def t164936 : CertTree := (.conflictDup 1 3 5 7)
theorem t164936_ok : checkTreeNode 11 72 12 [1,4,11,3,6,7,8,0,10,2] [] [] t164936 = true := by
  decide +kernel
def t164935 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t164935_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,8,0,10,2] [11] [] t164935 = true := by
  decide +kernel
def t164934 : CertTree := (.conflictDup 4 6 8 10)
theorem t164934_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,8,10,11,2] [] [] t164934 = true := by
  decide +kernel
def t164933 : CertTree := (.conflictDup 1 4 6 8)
theorem t164933_ok : checkTreeNode 11 72 12 [1,4,11,3,6,7,8,10,0,2] [] [] t164933 = true := by
  decide +kernel
def t164932 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t164932_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,8,10,0,2] [11] [] t164932 = true := by
  decide +kernel
def t128436 : CertTree := (.branch false t165007 [(2,t165008),(4,t165009)])
theorem t128436_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,10,8,7,2] [] [] t128436 = true := by
  dsimp only [t128436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165007_ok,t165008_ok,t165009_ok]
  decide +kernel
def t128435 : CertTree := (.branch false t165004 [(2,t165005),(6,t165006)])
theorem t128435_ok : checkTreeNode 11 72 11 [1,4,0,3,10,6,0,8,7,2] [] [] t128435 = true := by
  dsimp only [t128435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165004_ok,t165005_ok,t165006_ok]
  decide +kernel
def t128434 : CertTree := (.conflictDup 1 4 7 10)
theorem t128434_ok : checkTreeNode 11 72 11 [1,4,10,3,0,6,0,8,7,2] [] [] t128434 = true := by
  decide +kernel
def t128433 : CertTree := (.branch false t165000 [(2,t165001),(4,t165002),(6,t165003)])
theorem t128433_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,0,8,7,2] [10] [] t128433 = true := by
  dsimp only [t128433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165000_ok,t165001_ok,t165002_ok,t165003_ok]
  decide +kernel
def t128432 : CertTree := (.branch false t164997 [(2,t164998),(4,t164999)])
theorem t128432_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,8,10,7,2] [] [] t128432 = true := by
  dsimp only [t128432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164997_ok,t164998_ok,t164999_ok]
  decide +kernel
def t128431 : CertTree := (.branch false t164994 [(2,t164995),(7,t164996)])
theorem t128431_ok : checkTreeNode 11 72 11 [1,4,0,3,10,6,8,0,7,2] [] [] t128431 = true := by
  dsimp only [t128431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164994_ok,t164995_ok,t164996_ok]
  decide +kernel
def t128430 : CertTree := (.conflictDup 1 3 5 7)
theorem t128430_ok : checkTreeNode 11 72 11 [1,4,10,3,0,6,8,0,7,2] [] [] t128430 = true := by
  decide +kernel
def t128429 : CertTree := (.branch false t164990 [(2,t164991),(4,t164992),(7,t164993)])
theorem t128429_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,8,0,7,2] [10] [] t128429 = true := by
  dsimp only [t128429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164990_ok,t164991_ok,t164992_ok,t164993_ok]
  decide +kernel
def t128428 : CertTree := (.conflictDup 3 6 7 9)
theorem t128428_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,10,7,2] [] [] t128428 = true := by
  decide +kernel
def t128427 : CertTree := (.advance 3 5 t164989)
theorem t128427_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,10,0,7,2] [] [] t128427 = true := by
  dsimp only [t128427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164989_ok]
  decide +kernel
def t128426 : CertTree := (.conflictDup 1 3 4 6)
theorem t128426_ok : checkTreeNode 11 72 11 [1,4,10,3,8,6,0,0,7,2] [] [] t128426 = true := by
  decide +kernel
def t128425 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t128425_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,0,7,2] [10] [] t128425 = true := by
  decide +kernel
def t128424 : CertTree := (.branch false t164985 [(2,t164986),(4,t164987),(6,t164988)])
theorem t128424_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,0,7,8,2] [9] [] t128424 = true := by
  dsimp only [t128424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164985_ok,t164986_ok,t164987_ok,t164988_ok]
  decide +kernel
def t128423 : CertTree := (.conflictDup 4 6 7 9)
theorem t128423_ok : checkTreeNode 11 72 11 [1,4,0,3,10,6,8,7,9,2] [] [] t128423 = true := by
  decide +kernel
def t128422 : CertTree := (.conflictDup 0 4 7 10)
theorem t128422_ok : checkTreeNode 11 72 11 [1,4,10,3,0,6,8,7,9,2] [] [] t128422 = true := by
  decide +kernel
def t128421 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t128421_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,8,7,9,2] [10] [] t128421 = true := by
  decide +kernel
def t128420 : CertTree := (.conflictDup 3 6 7 9)
theorem t128420_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,9,7,10,2] [] [] t128420 = true := by
  decide +kernel
def t128419 : CertTree := (.conflictDup 0 3 5 7)
theorem t128419_ok : checkTreeNode 11 72 11 [1,4,10,3,8,6,9,7,0,2] [] [] t128419 = true := by
  decide +kernel
def t128418 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128418_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,9,7,0,2] [10] [] t128418 = true := by
  decide +kernel
def t128417 : CertTree := (.conflictDup 3 6 7 9)
theorem t128417_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,7,10,2] [9] [] t128417 = true := by
  decide +kernel
def t128416 : CertTree := (.conflictDup 3 6 6 8)
theorem t128416_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,10,7,0,2] [9] [] t128416 = true := by
  decide +kernel
def t128415 : CertTree := (.conflictDup 1 3 4 6)
theorem t128415_ok : checkTreeNode 11 72 11 [1,4,10,3,8,6,0,7,0,2] [9] [] t128415 = true := by
  decide +kernel
def t128414 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t128414_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,0,7,0,2] [10,9] [] t128414 = true := by
  decide +kernel
def t128413 : CertTree := (.conflictDup 5 7 7 9)
theorem t128413_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,10,7,9,2] [8] [] t128413 = true := by
  decide +kernel
def t128412 : CertTree := (.conflictDup 4 6 7 9)
theorem t128412_ok : checkTreeNode 11 72 11 [1,4,0,3,10,6,0,7,9,2] [8] [] t128412 = true := by
  decide +kernel
def t128411 : CertTree := (.conflictDup 0 4 7 10)
theorem t128411_ok : checkTreeNode 11 72 11 [1,4,10,3,0,6,0,7,9,2] [8] [] t128411 = true := by
  decide +kernel
def t128410 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128410_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,0,7,9,2] [10,8] [] t128410 = true := by
  decide +kernel
def t128409 : CertTree := (.conflictDup 3 5 8 10)
theorem t128409_ok : checkTreeNode 11 72 11 [1,4,0,3,9,6,0,7,10,2] [8] [] t128409 = true := by
  decide +kernel
def t128408 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t128408_ok : checkTreeNode 11 72 11 [1,4,0,3,9,6,10,7,0,2] [8] [] t128408 = true := by
  decide +kernel
def t128407 : CertTree := (.conflictDup 0 3 4 6)
theorem t128407_ok : checkTreeNode 11 72 11 [1,4,10,3,9,6,0,7,0,2] [8] [] t128407 = true := by
  decide +kernel
def t128406 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t128406_ok : checkTreeNode 11 72 11 [1,4,0,3,9,6,0,7,0,2] [10,8] [] t128406 = true := by
  decide +kernel
def t128405 : CertTree := (.branch false t164982 [(2,t164983),(4,t164984)])
theorem t128405_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,7,9,8,2] [] [] t128405 = true := by
  dsimp only [t128405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164982_ok,t164983_ok,t164984_ok]
  decide +kernel
def t128404 : CertTree := (.branch false t164979 [(2,t164980),(7,t164981)])
theorem t128404_ok : checkTreeNode 11 72 11 [1,4,0,3,9,6,7,0,8,2] [] [] t128404 = true := by
  dsimp only [t128404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164979_ok,t164980_ok,t164981_ok]
  decide +kernel
def t128403 : CertTree := (.conflictDup 3 6 7 10)
theorem t128403_ok : checkTreeNode 11 72 11 [1,4,0,3,10,6,7,8,9,2] [] [] t128403 = true := by
  decide +kernel
def t128402 : CertTree := (.conflictDup 1 4 7 9)
theorem t128402_ok : checkTreeNode 11 72 11 [1,4,10,3,0,6,7,8,9,2] [] [] t128402 = true := by
  decide +kernel
def t128401 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t128401_ok : checkTreeNode 11 72 11 [1,4,0,3,0,6,7,8,9,2] [10] [] t128401 = true := by
  decide +kernel
def t128400 : CertTree := (.conflictDup 4 7 7 10)
theorem t128400_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,7,9,10,2] [] [] t128400 = true := by
  decide +kernel
def t128399 : CertTree := (.conflictDup 2 4 5 7)
theorem t128399_ok : checkTreeNode 11 72 11 [1,4,10,3,8,6,7,9,0,2] [] [] t128399 = true := by
  decide +kernel
def t128398 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128398_ok : checkTreeNode 11 72 11 [1,4,0,3,8,6,7,9,0,2] [10] [] t128398 = true := by
  decide +kernel
def t128397 : CertTree := (.advance 8 10 t164978)
theorem t128397_ok : checkTreeNode 11 72 11 [1,4,0,3,7,6,0,8,9,2] [] [] t128397 = true := by
  dsimp only [t128397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164978_ok]
  decide +kernel
def t128396 : CertTree := (.branch false t164975 [(2,t164976),(8,t164977)])
theorem t128396_ok : checkTreeNode 11 72 11 [1,4,0,3,7,6,9,8,0,2] [] [] t128396 = true := by
  dsimp only [t128396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164975_ok,t164976_ok,t164977_ok]
  decide +kernel
def t128395 : CertTree := (.advance 8 10 t164974)
theorem t128395_ok : checkTreeNode 11 72 11 [1,4,0,3,7,6,8,0,9,2] [] [] t128395 = true := by
  dsimp only [t128395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164974_ok]
  decide +kernel
def t128394 : CertTree := (.branch false t164971 [(2,t164972),(8,t164973)])
theorem t128394_ok : checkTreeNode 11 72 11 [1,4,0,3,7,6,8,9,0,2] [] [] t128394 = true := by
  dsimp only [t128394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164971_ok,t164972_ok,t164973_ok]
  decide +kernel
def t128393 : CertTree := (.branch false t164967 [(2,t164968),(5,t164969),(6,t164970)])
theorem t128393_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,0,7,8,2] [] [] t128393 = true := by
  dsimp only [t128393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164967_ok,t164968_ok,t164969_ok,t164970_ok]
  decide +kernel
def t128392 : CertTree := (.branch false t164964 [(2,t164965),(5,t164966)])
theorem t128392_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,8,7,10,2] [] [] t128392 = true := by
  dsimp only [t128392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164964_ok,t164965_ok,t164966_ok]
  decide +kernel
def t128391 : CertTree := (.branch false t164961 [(2,t164962),(8,t164963)])
theorem t128391_ok : checkTreeNode 11 72 11 [1,4,0,3,6,10,8,7,0,2] [] [] t128391 = true := by
  dsimp only [t128391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164961_ok,t164962_ok,t164963_ok]
  decide +kernel
def t128390 : CertTree := (.conflictDup 0 3 6 8)
theorem t128390_ok : checkTreeNode 11 72 11 [1,4,10,3,6,0,8,7,0,2] [] [] t128390 = true := by
  decide +kernel
def t128389 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e4c731439882c518820c2),(666,p 0x54a4a0524e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t128389_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,8,7,0,2] [10] [] t128389 = true := by
  decide +kernel
def t128388 : CertTree := (.conflictDup 3 6 7 9)
theorem t128388_ok : checkTreeNode 11 72 11 [1,4,0,3,6,8,0,7,10,2] [] [] t128388 = true := by
  decide +kernel
def t128387 : CertTree := (.conflictDup 3 6 6 8)
theorem t128387_ok : checkTreeNode 11 72 11 [1,4,0,3,6,8,10,7,0,2] [] [] t128387 = true := by
  decide +kernel
def t128386 : CertTree := (.conflictDup 1 3 4 6)
theorem t128386_ok : checkTreeNode 11 72 11 [1,4,10,3,6,8,0,7,0,2] [] [] t128386 = true := by
  decide +kernel
def t128385 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t128385_ok : checkTreeNode 11 72 11 [1,4,0,3,6,8,0,7,0,2] [10] [] t128385 = true := by
  decide +kernel
def t128384 : CertTree := (.branch false t164957 [(2,t164958),(5,t164959),(7,t164960)])
theorem t128384_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,7,0,8,2] [] [] t128384 = true := by
  dsimp only [t128384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164957_ok,t164958_ok,t164959_ok,t164960_ok]
  decide +kernel
def t128383 : CertTree := (.branch false t164954 [(2,t164955),(5,t164956)])
theorem t128383_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,7,8,10,2] [] [] t128383 = true := by
  dsimp only [t128383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164954_ok,t164955_ok,t164956_ok]
  decide +kernel
def t128382 : CertTree := (.branch false t164951 [(2,t164952),(8,t164953)])
theorem t128382_ok : checkTreeNode 11 72 11 [1,4,0,3,6,10,7,8,0,2] [] [] t128382 = true := by
  dsimp only [t128382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164951_ok,t164952_ok,t164953_ok]
  decide +kernel
def t128381 : CertTree := (.conflictDup 0 3 6 8)
theorem t128381_ok : checkTreeNode 11 72 11 [1,4,10,3,6,0,7,8,0,2] [] [] t128381 = true := by
  decide +kernel
def t128380 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e4c731439882c518820c2),(666,p 0x54a4a0524e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t128380_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,7,8,0,2] [10] [] t128380 = true := by
  decide +kernel
def t128379 : CertTree := (.branch false t164948 [(2,t164949),(7,t164950)])
theorem t128379_ok : checkTreeNode 11 72 11 [1,4,0,3,6,8,7,0,10,2] [] [] t128379 = true := by
  dsimp only [t128379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164948_ok,t164949_ok,t164950_ok]
  decide +kernel
def t128378 : CertTree := (.conflictDup 3 6 6 8)
theorem t128378_ok : checkTreeNode 11 72 11 [1,4,0,3,6,8,7,10,0,2] [] [] t128378 = true := by
  decide +kernel
def t128377 : CertTree := (.conflictDup 0 3 5 7)
theorem t128377_ok : checkTreeNode 11 72 11 [1,4,10,3,6,8,7,0,0,2] [] [] t128377 = true := by
  decide +kernel
def t128376 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t128376_ok : checkTreeNode 11 72 11 [1,4,0,3,6,8,7,0,0,2] [10] [] t128376 = true := by
  decide +kernel
def t128375 : CertTree := (.branch false t164944 [(2,t164945),(6,t164946),(7,t164947)])
theorem t128375_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,0,0,8,2] [] [] t128375 = true := by
  dsimp only [t128375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164944_ok,t164945_ok,t164946_ok,t164947_ok]
  decide +kernel
def t128374 : CertTree := (.branch false t164941 [(2,t164942),(6,t164943)])
theorem t128374_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,0,8,10,2] [] [] t128374 = true := by
  dsimp only [t128374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164941_ok,t164942_ok,t164943_ok]
  decide +kernel
def t128373 : CertTree := (.branch false t164938 [(2,t164939),(8,t164940)])
theorem t128373_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,10,8,0,2] [] [] t128373 = true := by
  dsimp only [t128373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164938_ok,t164939_ok,t164940_ok]
  decide +kernel
def t128372 : CertTree := (.conflictDup 2 4 4 6)
theorem t128372_ok : checkTreeNode 11 72 11 [1,4,10,3,6,7,0,8,0,2] [] [] t128372 = true := by
  decide +kernel
def t128371 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t128371_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,0,8,0,2] [10] [] t128371 = true := by
  decide +kernel
def t128370 : CertTree := (.branch false t164935 [(2,t164936),(7,t164937)])
theorem t128370_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,8,0,10,2] [] [] t128370 = true := by
  dsimp only [t128370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164935_ok,t164936_ok,t164937_ok]
  decide +kernel
def t128369 : CertTree := (.branch false t164932 [(2,t164933),(8,t164934)])
theorem t128369_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,8,10,0,2] [] [] t128369 = true := by
  dsimp only [t128369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164932_ok,t164933_ok,t164934_ok]
  decide +kernel
def t128368 : CertTree := (.conflictDup 0 3 5 7)
theorem t128368_ok : checkTreeNode 11 72 11 [1,4,10,3,6,7,8,0,0,2] [] [] t128368 = true := by
  decide +kernel
def t128367 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t128367_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,8,0,0,2] [10] [] t128367 = true := by
  decide +kernel
def t88970 : CertTree := (.branch false t128433 [(2,t128434),(4,t128435),(6,t128436)])
theorem t88970_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,8,7,2] [] [] t88970 = true := by
  dsimp only [t88970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128433_ok,t128434_ok,t128435_ok,t128436_ok]
  decide +kernel
def t88969 : CertTree := (.branch false t128429 [(2,t128430),(4,t128431),(7,t128432)])
theorem t88969_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,8,0,7,2] [] [] t88969 = true := by
  dsimp only [t88969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128429_ok,t128430_ok,t128431_ok,t128432_ok]
  decide +kernel
def t88968 : CertTree := (.branch false t128425 [(2,t128426),(6,t128427),(7,t128428)])
theorem t88968_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,0,0,7,2] [] [] t88968 = true := by
  dsimp only [t88968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128425_ok,t128426_ok,t128427_ok,t128428_ok]
  decide +kernel
def t88967 : CertTree := (.conflictDup 5 7 7 9)
theorem t88967_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,9,7,8,2] [] [] t88967 = true := by
  decide +kernel
def t88966 : CertTree := (.conflictDup 4 6 7 9)
theorem t88966_ok : checkTreeNode 11 72 10 [1,4,0,3,9,6,0,7,8,2] [] [] t88966 = true := by
  decide +kernel
def t88965 : CertTree := (.conflictDup 0 4 7 10)
theorem t88965_ok : checkTreeNode 11 72 10 [1,4,9,3,0,6,0,7,8,2] [] [] t88965 = true := by
  decide +kernel
def t88964 : CertTree := (.advance 8 10 t128424)
theorem t88964_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,7,8,2] [9] [] t88964 = true := by
  dsimp only [t88964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128424_ok]
  decide +kernel
def t88963 : CertTree := (.branch false t128421 [(2,t128422),(4,t128423)])
theorem t88963_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,8,7,9,2] [] [] t88963 = true := by
  dsimp only [t88963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128421_ok,t128422_ok,t128423_ok]
  decide +kernel
def t88962 : CertTree := (.conflictDup 4 6 6 8)
theorem t88962_ok : checkTreeNode 11 72 10 [1,4,0,3,9,6,8,7,0,2] [] [] t88962 = true := by
  decide +kernel
def t88961 : CertTree := (.conflictDup 0 3 5 7)
theorem t88961_ok : checkTreeNode 11 72 10 [1,4,9,3,0,6,8,7,0,2] [] [] t88961 = true := by
  decide +kernel
def t88960 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e25261e39482c518820c2),(666,p 0x2a525029271e39482c418820c2),(1334,p 0x4a52)] [])
theorem t88960_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,8,7,0,2] [9] [] t88960 = true := by
  decide +kernel
def t88959 : CertTree := (.conflictDup 3 5 8 10)
theorem t88959_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,0,7,9,2] [] [] t88959 = true := by
  decide +kernel
def t88958 : CertTree := (.branch false t128418 [(2,t128419),(8,t128420)])
theorem t88958_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,9,7,0,2] [] [] t88958 = true := by
  dsimp only [t88958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128418_ok,t128419_ok,t128420_ok]
  decide +kernel
def t88957 : CertTree := (.conflictDup 0 3 4 6)
theorem t88957_ok : checkTreeNode 11 72 10 [1,4,9,3,8,6,0,7,0,2] [] [] t88957 = true := by
  decide +kernel
def t88956 : CertTree := (.branch false t128414 [(2,t128415),(6,t128416),(8,t128417)])
theorem t88956_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,0,7,0,2] [9] [] t88956 = true := by
  dsimp only [t88956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128414_ok,t128415_ok,t128416_ok,t128417_ok]
  decide +kernel
def t88955 : CertTree := (.conflictDup 2 4 8 10)
theorem t88955_ok : checkTreeNode 11 72 10 [1,4,8,3,0,6,0,7,9,2] [] [] t88955 = true := by
  decide +kernel
def t88954 : CertTree := (.conflictDup 0 4 6 8)
theorem t88954_ok : checkTreeNode 11 72 10 [1,4,8,3,0,6,9,7,0,2] [] [] t88954 = true := by
  decide +kernel
def t88953 : CertTree := (.conflictDup 1 4 4 6)
theorem t88953_ok : checkTreeNode 11 72 10 [1,4,8,3,9,6,0,7,0,2] [] [] t88953 = true := by
  decide +kernel
def t88952 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88952_ok : checkTreeNode 11 72 10 [1,4,8,3,0,6,0,7,0,2] [9] [] t88952 = true := by
  decide +kernel
def t88951 : CertTree := (.branch false t128410 [(2,t128411),(4,t128412),(6,t128413)])
theorem t88951_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,7,9,2] [8] [] t88951 = true := by
  dsimp only [t88951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128410_ok,t128411_ok,t128412_ok,t128413_ok]
  decide +kernel
def t88950 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e25261e39482c518820c2),(666,p 0x2a525029271e39482c418820c2),(1334,p 0x4a52)] [])
theorem t88950_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,9,7,0,2] [8] [] t88950 = true := by
  decide +kernel
def t88949 : CertTree := (.branch false t128406 [(2,t128407),(6,t128408),(8,t128409)])
theorem t88949_ok : checkTreeNode 11 72 10 [1,4,0,3,9,6,0,7,0,2] [8] [] t88949 = true := by
  dsimp only [t88949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128406_ok,t128407_ok,t128408_ok,t128409_ok]
  decide +kernel
def t88948 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88948_ok : checkTreeNode 11 72 10 [1,4,9,3,0,6,0,7,0,2] [8] [] t88948 = true := by
  decide +kernel
def t88947 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t88947_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,0,7,0,2] [9,8] [] t88947 = true := by
  decide +kernel
def t88946 : CertTree := (.advance 8 10 t128405)
theorem t88946_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,7,9,8,2] [] [] t88946 = true := by
  dsimp only [t88946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128405_ok]
  decide +kernel
def t88945 : CertTree := (.advance 8 10 t128404)
theorem t88945_ok : checkTreeNode 11 72 10 [1,4,0,3,9,6,7,0,8,2] [] [] t88945 = true := by
  dsimp only [t88945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128404_ok]
  decide +kernel
def t88944 : CertTree := (.conflictDup 1 3 5 7)
theorem t88944_ok : checkTreeNode 11 72 10 [1,4,9,3,0,6,7,0,8,2] [] [] t88944 = true := by
  decide +kernel
def t88943 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t88943_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,7,0,8,2] [9] [] t88943 = true := by
  decide +kernel
def t88942 : CertTree := (.branch false t128401 [(2,t128402),(4,t128403)])
theorem t88942_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,7,8,9,2] [] [] t88942 = true := by
  dsimp only [t88942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128401_ok,t128402_ok,t128403_ok]
  decide +kernel
def t88941 : CertTree := (.conflictDup 4 6 6 8)
theorem t88941_ok : checkTreeNode 11 72 10 [1,4,0,3,9,6,7,8,0,2] [] [] t88941 = true := by
  decide +kernel
def t88940 : CertTree := (.conflictDup 1 3 5 7)
theorem t88940_ok : checkTreeNode 11 72 10 [1,4,9,3,0,6,7,8,0,2] [] [] t88940 = true := by
  decide +kernel
def t88939 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t88939_ok : checkTreeNode 11 72 10 [1,4,0,3,0,6,7,8,0,2] [9] [] t88939 = true := by
  decide +kernel
def t88938 : CertTree := (.conflictDup 3 5 8 10)
theorem t88938_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,7,0,9,2] [] [] t88938 = true := by
  decide +kernel
def t88937 : CertTree := (.branch false t128398 [(2,t128399),(8,t128400)])
theorem t88937_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,7,9,0,2] [] [] t88937 = true := by
  dsimp only [t88937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128398_ok,t128399_ok,t128400_ok]
  decide +kernel
def t88936 : CertTree := (.conflictDup 1 3 5 7)
theorem t88936_ok : checkTreeNode 11 72 10 [1,4,9,3,8,6,7,0,0,2] [] [] t88936 = true := by
  decide +kernel
def t88935 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t88935_ok : checkTreeNode 11 72 10 [1,4,0,3,8,6,7,0,0,2] [9] [] t88935 = true := by
  decide +kernel
def t88934 : CertTree := (.advance 3 5 t128397)
theorem t88934_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,0,8,9,2] [] [] t88934 = true := by
  dsimp only [t88934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128397_ok]
  decide +kernel
def t88933 : CertTree := (.advance 3 5 t128396)
theorem t88933_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,9,8,0,2] [] [] t88933 = true := by
  dsimp only [t88933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128396_ok]
  decide +kernel
def t88932 : CertTree := (.conflictDup 1 3 4 6)
theorem t88932_ok : checkTreeNode 11 72 10 [1,4,9,3,7,6,0,8,0,2] [] [] t88932 = true := by
  decide +kernel
def t88931 : CertTree := (.dual 9998 [(833,p 0x54a4a0a90730839439c834618830c2),(2500,p 0xa4a439ce)] [])
theorem t88931_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,0,8,0,2] [9] [] t88931 = true := by
  decide +kernel
def t88930 : CertTree := (.advance 3 5 t128395)
theorem t88930_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,8,0,9,2] [] [] t88930 = true := by
  dsimp only [t88930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128395_ok]
  decide +kernel
def t88929 : CertTree := (.advance 3 5 t128394)
theorem t88929_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,8,9,0,2] [] [] t88929 = true := by
  dsimp only [t88929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128394_ok]
  decide +kernel
def t88928 : CertTree := (.conflictDup 0 3 5 7)
theorem t88928_ok : checkTreeNode 11 72 10 [1,4,9,3,7,6,8,0,0,2] [] [] t88928 = true := by
  decide +kernel
def t88927 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t88927_ok : checkTreeNode 11 72 10 [1,4,0,3,7,6,8,0,0,2] [9] [] t88927 = true := by
  decide +kernel
def t88926 : CertTree := (.advance 8 10 t128393)
theorem t88926_ok : checkTreeNode 11 72 10 [1,4,0,3,6,0,0,7,8,2] [] [] t88926 = true := by
  dsimp only [t88926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128393_ok]
  decide +kernel
def t88925 : CertTree := (.branch false t128389 [(2,t128390),(5,t128391),(8,t128392)])
theorem t88925_ok : checkTreeNode 11 72 10 [1,4,0,3,6,0,8,7,0,2] [] [] t88925 = true := by
  dsimp only [t88925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128389_ok,t128390_ok,t128391_ok,t128392_ok]
  decide +kernel
def t88924 : CertTree := (.branch false t128385 [(2,t128386),(6,t128387),(8,t128388)])
theorem t88924_ok : checkTreeNode 11 72 10 [1,4,0,3,6,8,0,7,0,2] [] [] t88924 = true := by
  dsimp only [t88924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128385_ok,t128386_ok,t128387_ok,t128388_ok]
  decide +kernel
def t88923 : CertTree := (.advance 8 10 t128384)
theorem t88923_ok : checkTreeNode 11 72 10 [1,4,0,3,6,0,7,0,8,2] [] [] t88923 = true := by
  dsimp only [t88923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128384_ok]
  decide +kernel
def t88922 : CertTree := (.branch false t128380 [(2,t128381),(5,t128382),(8,t128383)])
theorem t88922_ok : checkTreeNode 11 72 10 [1,4,0,3,6,0,7,8,0,2] [] [] t88922 = true := by
  dsimp only [t88922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128380_ok,t128381_ok,t128382_ok,t128383_ok]
  decide +kernel
def t88921 : CertTree := (.branch false t128376 [(2,t128377),(7,t128378),(8,t128379)])
theorem t88921_ok : checkTreeNode 11 72 10 [1,4,0,3,6,8,7,0,0,2] [] [] t88921 = true := by
  dsimp only [t88921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128376_ok,t128377_ok,t128378_ok,t128379_ok]
  decide +kernel
def t88920 : CertTree := (.advance 8 10 t128375)
theorem t88920_ok : checkTreeNode 11 72 10 [1,4,0,3,6,7,0,0,8,2] [] [] t88920 = true := by
  dsimp only [t88920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128375_ok]
  decide +kernel
def t88919 : CertTree := (.branch false t128371 [(2,t128372),(6,t128373),(8,t128374)])
theorem t88919_ok : checkTreeNode 11 72 10 [1,4,0,3,6,7,0,8,0,2] [] [] t88919 = true := by
  dsimp only [t88919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128371_ok,t128372_ok,t128373_ok,t128374_ok]
  decide +kernel
def t88918 : CertTree := (.branch false t128367 [(2,t128368),(7,t128369),(8,t128370)])
theorem t88918_ok : checkTreeNode 11 72 10 [1,4,0,3,6,7,8,0,0,2] [] [] t88918 = true := by
  dsimp only [t88918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128367_ok,t128368_ok,t128369_ok,t128370_ok]
  decide +kernel
def t53469 : CertTree := (.advance 8 10 t88970)
theorem t53469_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,8,7,2] [] [] t53469 = true := by
  dsimp only [t53469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88970_ok]
  decide +kernel
def t53468 : CertTree := (.advance 8 10 t88969)
theorem t53468_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,8,0,7,2] [] [] t53468 = true := by
  dsimp only [t53468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88969_ok]
  decide +kernel
def t53467 : CertTree := (.advance 8 10 t88968)
theorem t53467_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,0,0,7,2] [] [] t53467 = true := by
  dsimp only [t53467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88968_ok]
  decide +kernel
def t53466 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t53466_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,0,0,7,2] [] [] t53466 = true := by
  decide +kernel
def t53465 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a),(1667,p 0x39ce)] [])
theorem t53465_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,0,7,2] [8] [] t53465 = true := by
  decide +kernel
def t53464 : CertTree := (.branch false t88964 [(2,t88965),(4,t88966),(6,t88967)])
theorem t53464_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,7,8,2] [] [] t53464 = true := by
  dsimp only [t53464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88964_ok,t88965_ok,t88966_ok,t88967_ok]
  decide +kernel
def t53463 : CertTree := (.branch false t88960 [(2,t88961),(4,t88962),(8,t88963)])
theorem t53463_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,8,7,0,2] [] [] t53463 = true := by
  dsimp only [t53463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88960_ok,t88961_ok,t88962_ok,t88963_ok]
  decide +kernel
def t53462 : CertTree := (.branch false t88956 [(2,t88957),(6,t88958),(8,t88959)])
theorem t53462_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,0,7,0,2] [] [] t53462 = true := by
  dsimp only [t53462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88956_ok,t88957_ok,t88958_ok,t88959_ok]
  decide +kernel
def t53461 : CertTree := (.branch false t88952 [(4,t88953),(6,t88954),(8,t88955)])
theorem t53461_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,0,7,0,2] [] [] t53461 = true := by
  dsimp only [t53461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88952_ok,t88953_ok,t88954_ok,t88955_ok]
  decide +kernel
def t53460 : CertTree := (.branch false t88947 [(2,t88948),(4,t88949),(6,t88950),(8,t88951)])
theorem t53460_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,0,7,0,2] [8] [] t53460 = true := by
  dsimp only [t53460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88947_ok,t88948_ok,t88949_ok,t88950_ok,t88951_ok]
  decide +kernel
def t53459 : CertTree := (.branch false t88943 [(2,t88944),(4,t88945),(7,t88946)])
theorem t53459_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,7,0,8,2] [] [] t53459 = true := by
  dsimp only [t53459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88943_ok,t88944_ok,t88945_ok,t88946_ok]
  decide +kernel
def t53458 : CertTree := (.branch false t88939 [(2,t88940),(4,t88941),(8,t88942)])
theorem t53458_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,7,8,0,2] [] [] t53458 = true := by
  dsimp only [t53458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88939_ok,t88940_ok,t88941_ok,t88942_ok]
  decide +kernel
def t53457 : CertTree := (.branch false t88935 [(2,t88936),(7,t88937),(8,t88938)])
theorem t53457_ok : checkTreeNode 11 72 9 [1,4,0,3,8,6,7,0,0,2] [] [] t53457 = true := by
  dsimp only [t53457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88935_ok,t88936_ok,t88937_ok,t88938_ok]
  decide +kernel
def t53456 : CertTree := (.conflictDup 0 3 5 7)
theorem t53456_ok : checkTreeNode 11 72 9 [1,4,8,3,0,6,7,0,0,2] [] [] t53456 = true := by
  decide +kernel
def t53455 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t53455_ok : checkTreeNode 11 72 9 [1,4,0,3,0,6,7,0,0,2] [8] [] t53455 = true := by
  decide +kernel
def t53454 : CertTree := (.conflictDup 3 5 8 10)
theorem t53454_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,0,0,8,2] [] [] t53454 = true := by
  decide +kernel
def t53453 : CertTree := (.branch false t88931 [(2,t88932),(6,t88933),(8,t88934)])
theorem t53453_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,0,8,0,2] [] [] t53453 = true := by
  dsimp only [t53453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88931_ok,t88932_ok,t88933_ok,t88934_ok]
  decide +kernel
def t53452 : CertTree := (.branch false t88927 [(2,t88928),(7,t88929),(8,t88930)])
theorem t53452_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,8,0,0,2] [] [] t53452 = true := by
  dsimp only [t53452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88927_ok,t88928_ok,t88929_ok,t88930_ok]
  decide +kernel
def t53451 : CertTree := (.conflictDup 0 3 4 6)
theorem t53451_ok : checkTreeNode 11 72 9 [1,4,8,3,7,6,0,0,0,2] [] [] t53451 = true := by
  decide +kernel
def t53450 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t53450_ok : checkTreeNode 11 72 9 [1,4,0,3,7,6,0,0,0,2] [8] [] t53450 = true := by
  decide +kernel
def t53449 : CertTree := (.advance 3 5 t88926)
theorem t53449_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,0,7,8,2] [] [] t53449 = true := by
  dsimp only [t53449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88926_ok]
  decide +kernel
def t53448 : CertTree := (.advance 3 5 t88925)
theorem t53448_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,8,7,0,2] [] [] t53448 = true := by
  dsimp only [t53448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88925_ok]
  decide +kernel
def t53447 : CertTree := (.advance 3 5 t88924)
theorem t53447_ok : checkTreeNode 11 72 9 [1,4,0,3,6,8,0,7,0,2] [] [] t53447 = true := by
  dsimp only [t53447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88924_ok]
  decide +kernel
def t53446 : CertTree := (.dual 5001 [(379,p 0xa9494154483143988),(227,p 0xa9494113c63143188),(909,p 0x29291e318c)] [])
theorem t53446_ok : checkTreeNode 11 72 9 [1,4,8,3,6,0,0,7,0,2] [] [] t53446 = true := by
  decide +kernel
def t53445 : CertTree := (.dual 5001 [(379,p 0xa94941544831439882c518828c2),(227,p 0xa9494113c631431882c418820c2),(909,p 0x29291e318c)] [])
theorem t53445_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,0,7,0,2] [8] [] t53445 = true := by
  decide +kernel
def t53444 : CertTree := (.advance 3 5 t88923)
theorem t53444_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,7,0,8,2] [] [] t53444 = true := by
  dsimp only [t53444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88923_ok]
  decide +kernel
def t53443 : CertTree := (.advance 3 5 t88922)
theorem t53443_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,7,8,0,2] [] [] t53443 = true := by
  dsimp only [t53443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88922_ok]
  decide +kernel
def t53442 : CertTree := (.advance 3 5 t88921)
theorem t53442_ok : checkTreeNode 11 72 9 [1,4,0,3,6,8,7,0,0,2] [] [] t53442 = true := by
  dsimp only [t53442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88921_ok]
  decide +kernel
def t53441 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t53441_ok : checkTreeNode 11 72 9 [1,4,8,3,6,0,7,0,0,2] [] [] t53441 = true := by
  decide +kernel
def t53440 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t53440_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,7,0,0,2] [8] [] t53440 = true := by
  decide +kernel
def t53439 : CertTree := (.advance 3 5 t88920)
theorem t53439_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,0,0,8,2] [] [] t53439 = true := by
  dsimp only [t53439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88920_ok]
  decide +kernel
def t53438 : CertTree := (.advance 3 5 t88919)
theorem t53438_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,0,8,0,2] [] [] t53438 = true := by
  dsimp only [t53438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88919_ok]
  decide +kernel
def t53437 : CertTree := (.advance 3 5 t88918)
theorem t53437_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,8,0,0,2] [] [] t53437 = true := by
  dsimp only [t53437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88918_ok]
  decide +kernel
def t53436 : CertTree := (.conflictDup 0 3 4 6)
theorem t53436_ok : checkTreeNode 11 72 9 [1,4,8,3,6,7,0,0,0,2] [] [] t53436 = true := by
  decide +kernel
def t53435 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t53435_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,0,0,0,2] [8] [] t53435 = true := by
  decide +kernel
def t27412 : CertTree := (.branch false t53465 [(2,t53466),(4,t53467),(6,t53468),(7,t53469)])
theorem t27412_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,0,7,2] [] [] t27412 = true := by
  dsimp only [t27412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53465_ok,t53466_ok,t53467_ok,t53468_ok,t53469_ok]
  decide +kernel
def t27411 : CertTree := (.branch false t53460 [(2,t53461),(4,t53462),(6,t53463),(8,t53464)])
theorem t27411_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,7,0,2] [] [] t27411 = true := by
  dsimp only [t27411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53460_ok,t53461_ok,t53462_ok,t53463_ok,t53464_ok]
  decide +kernel
def t27410 : CertTree := (.branch false t53455 [(2,t53456),(4,t53457),(7,t53458),(8,t53459)])
theorem t27410_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,7,0,0,2] [] [] t27410 = true := by
  dsimp only [t27410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53455_ok,t53456_ok,t53457_ok,t53458_ok,t53459_ok]
  decide +kernel
def t27409 : CertTree := (.branch false t53450 [(2,t53451),(6,t53452),(7,t53453),(8,t53454)])
theorem t27409_ok : checkTreeNode 11 72 8 [1,4,0,3,7,6,0,0,0,2] [] [] t27409 = true := by
  dsimp only [t27409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53450_ok,t53451_ok,t53452_ok,t53453_ok,t53454_ok]
  decide +kernel
def t27408 : CertTree := (.dual 10000 [(1667,p 0x155511ce61a2948),(1666,p 0x154511ce61a2948)] [])
theorem t27408_ok : checkTreeNode 11 72 8 [1,4,7,3,0,6,0,0,0,2] [] [] t27408 = true := by
  decide +kernel
def t27407 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t27407_ok : checkTreeNode 11 72 8 [1,4,0,3,0,6,0,0,0,2] [7] [] t27407 = true := by
  decide +kernel
def t27406 : CertTree := (.conflictDup 3 5 8 10)
theorem t27406_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,0,7,2] [] [] t27406 = true := by
  decide +kernel
def t27405 : CertTree := (.branch false t53445 [(2,t53446),(5,t53447),(6,t53448),(8,t53449)])
theorem t27405_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,7,0,2] [] [] t27405 = true := by
  dsimp only [t27405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53445_ok,t53446_ok,t53447_ok,t53448_ok,t53449_ok]
  decide +kernel
def t27404 : CertTree := (.branch false t53440 [(2,t53441),(5,t53442),(7,t53443),(8,t53444)])
theorem t27404_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,7,0,0,2] [] [] t27404 = true := by
  dsimp only [t27404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53440_ok,t53441_ok,t53442_ok,t53443_ok,t53444_ok]
  decide +kernel
def t27403 : CertTree := (.branch false t53435 [(2,t53436),(6,t53437),(7,t53438),(8,t53439)])
theorem t27403_ok : checkTreeNode 11 72 8 [1,4,0,3,6,7,0,0,0,2] [] [] t27403 = true := by
  dsimp only [t27403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53435_ok,t53436_ok,t53437_ok,t53438_ok,t53439_ok]
  decide +kernel
def t27402 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t27402_ok : checkTreeNode 11 72 8 [1,4,7,3,6,0,0,0,0,2] [] [] t27402 = true := by
  decide +kernel
def t27401 : CertTree := (.dual 10 [(1,p 0x1555544731439882c518828c2),(1,p 0x1544f34631418c6),(1,p 0x2a89e318c)] [])
theorem t27401_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,0,0,2] [7] [] t27401 = true := by
  decide +kernel
def t11271 : CertTree := (.branch false t27407 [(2,t27408),(4,t27409),(6,t27410),(7,t27411),(8,t27412)])
theorem t11271_ok : checkTreeNode 11 72 7 [1,4,0,3,0,6,0,0,0,2] [] [] t11271 = true := by
  dsimp only [t11271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27407_ok,t27408_ok,t27409_ok,t27410_ok,t27411_ok,t27412_ok]
  decide +kernel
def t11270 : CertTree := (.branch false t27401 [(2,t27402),(5,t27403),(6,t27404),(7,t27405),(8,t27406)])
theorem t11270_ok : checkTreeNode 11 72 7 [1,4,0,3,6,0,0,0,0,2] [] [] t11270 = true := by
  dsimp only [t11270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27401_ok,t27402_ok,t27403_ok,t27404_ok,t27405_ok,t27406_ok]
  decide +kernel
end Pure11L72
