import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228184 : CertTree := (.conflictDup 0 3 7 10)
theorem t228184_ok : checkTreeNode 11 72 16 [4,7,9,1,12,6,8,15,2,3] [] [] t228184 = true := by
  decide +kernel
def t228183 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228183_ok : checkTreeNode 11 72 16 [4,7,9,1,12,6,8,0,2,3] [15] [] t228183 = true := by
  decide +kernel
def t225197 : CertTree := (.branch false t228183 [(7,t228184)])
theorem t225197_ok : checkTreeNode 11 72 15 [4,7,9,1,12,6,8,0,2,3] [] [] t225197 = true := by
  dsimp only [t225197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228183_ok,t228184_ok]
  decide +kernel
def t218847 : CertTree := (.advance 5 7 t225197)
theorem t218847_ok : checkTreeNode 11 72 14 [4,7,9,1,12,6,8,0,2,3] [] [] t218847 = true := by
  dsimp only [t218847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225197_ok]
  decide +kernel
def t218846 : CertTree := (.conflictDup 4 6 6 8)
theorem t218846_ok : checkTreeNode 11 72 14 [4,8,0,1,6,13,10,9,2,3] [] [] t218846 = true := by
  decide +kernel
def t218845 : CertTree := (.conflictDup 2 4 7 10)
theorem t218845_ok : checkTreeNode 11 72 14 [4,8,13,1,6,0,10,9,2,3] [] [] t218845 = true := by
  decide +kernel
def t218844 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t218844_ok : checkTreeNode 11 72 14 [4,8,0,1,6,0,10,9,2,3] [13] [] t218844 = true := by
  decide +kernel
def t204969 : CertTree := (.conflictDup 3 5 7 10)
theorem t204969_ok : checkTreeNode 11 72 13 [4,7,0,1,12,6,9,8,2,3] [] [] t204969 = true := by
  decide +kernel
def t204968 : CertTree := (.conflictDup 2 4 7 10)
theorem t204968_ok : checkTreeNode 11 72 13 [4,7,12,1,0,6,9,8,2,3] [] [] t204968 = true := by
  decide +kernel
def t204967 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204967_ok : checkTreeNode 11 72 13 [4,7,0,1,0,6,9,8,2,3] [12] [] t204967 = true := by
  decide +kernel
def t204966 : CertTree := (.conflictDup 5 7 7 9)
theorem t204966_ok : checkTreeNode 11 72 13 [4,7,0,1,9,6,8,12,2,3] [] [] t204966 = true := by
  decide +kernel
def t204965 : CertTree := (.conflictDup 0 3 4 7)
theorem t204965_ok : checkTreeNode 11 72 13 [4,7,12,1,9,6,8,0,2,3] [] [] t204965 = true := by
  decide +kernel
def t204964 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204964_ok : checkTreeNode 11 72 13 [4,7,0,1,9,6,8,0,2,3] [12] [] t204964 = true := by
  decide +kernel
def t204963 : CertTree := (.conflictDup 1 4 7 10)
theorem t204963_ok : checkTreeNode 11 72 13 [4,7,9,1,0,6,8,12,2,3] [] [] t204963 = true := by
  decide +kernel
def t204962 : CertTree := (.advance 3 5 t218847)
theorem t204962_ok : checkTreeNode 11 72 13 [4,7,9,1,12,6,8,0,2,3] [] [] t204962 = true := by
  dsimp only [t204962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218847_ok]
  decide +kernel
def t204961 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204961_ok : checkTreeNode 11 72 13 [4,7,9,1,0,6,8,0,2,3] [12] [] t204961 = true := by
  decide +kernel
def t204960 : CertTree := (.conflictDup 4 6 7 9)
theorem t204960_ok : checkTreeNode 11 72 13 [4,7,0,1,8,6,10,12,2,3] [] [] t204960 = true := by
  decide +kernel
def t204959 : CertTree := (.conflictDup 0 4 4 7)
theorem t204959_ok : checkTreeNode 11 72 13 [4,7,12,1,8,6,10,0,2,3] [] [] t204959 = true := by
  decide +kernel
def t204958 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204958_ok : checkTreeNode 11 72 13 [4,7,0,1,8,6,10,0,2,3] [12] [] t204958 = true := by
  decide +kernel
def t204957 : CertTree := (.conflictDup 3 6 6 9)
theorem t204957_ok : checkTreeNode 11 72 13 [4,11,0,1,6,12,9,8,2,3] [] [] t204957 = true := by
  decide +kernel
def t204956 : CertTree := (.conflictDup 2 4 7 10)
theorem t204956_ok : checkTreeNode 11 72 13 [4,11,12,1,6,0,9,8,2,3] [] [] t204956 = true := by
  decide +kernel
def t204955 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204955_ok : checkTreeNode 11 72 13 [4,11,0,1,6,0,9,8,2,3] [12] [] t204955 = true := by
  decide +kernel
def t204954 : CertTree := (.branch false t218844 [(2,t218845),(5,t218846)])
theorem t204954_ok : checkTreeNode 11 72 13 [4,8,0,1,6,0,10,9,2,3] [] [] t204954 = true := by
  dsimp only [t204954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218844_ok,t218845_ok,t218846_ok]
  decide +kernel
def t179830 : CertTree := (.conflictDup 5 7 7 9)
theorem t179830_ok : checkTreeNode 11 72 12 [4,10,8,1,0,6,7,11,2,3] [] [] t179830 = true := by
  decide +kernel
def t179829 : CertTree := (.conflictDup 1 3 3 6)
theorem t179829_ok : checkTreeNode 11 72 12 [4,10,8,1,11,6,7,0,2,3] [] [] t179829 = true := by
  decide +kernel
def t179828 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179828_ok : checkTreeNode 11 72 12 [4,10,8,1,0,6,7,0,2,3] [11] [] t179828 = true := by
  decide +kernel
def t179827 : CertTree := (.conflictDup 3 6 7 10)
theorem t179827_ok : checkTreeNode 11 72 12 [4,8,0,1,9,6,7,11,2,3] [] [] t179827 = true := by
  decide +kernel
def t179826 : CertTree := (.conflictDup 0 3 3 7)
theorem t179826_ok : checkTreeNode 11 72 12 [4,8,11,1,9,6,7,0,2,3] [] [] t179826 = true := by
  decide +kernel
def t179825 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179825_ok : checkTreeNode 11 72 12 [4,8,0,1,9,6,7,0,2,3] [11] [] t179825 = true := by
  decide +kernel
def t179824 : CertTree := (.conflictDup 5 7 7 9)
theorem t179824_ok : checkTreeNode 11 72 12 [4,8,9,1,0,6,7,11,2,3] [] [] t179824 = true := by
  decide +kernel
def t179823 : CertTree := (.conflictDup 1 3 4 6)
theorem t179823_ok : checkTreeNode 11 72 12 [4,8,9,1,11,6,7,0,2,3] [] [] t179823 = true := by
  decide +kernel
def t179822 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179822_ok : checkTreeNode 11 72 12 [4,8,9,1,0,6,7,0,2,3] [11] [] t179822 = true := by
  decide +kernel
def t179821 : CertTree := (.conflictDup 0 4 6 9)
theorem t179821_ok : checkTreeNode 11 72 12 [4,10,7,1,0,6,9,11,2,3] [] [] t179821 = true := by
  decide +kernel
def t179820 : CertTree := (.conflictDup 1 3 4 6)
theorem t179820_ok : checkTreeNode 11 72 12 [4,10,7,1,11,6,9,0,2,3] [] [] t179820 = true := by
  decide +kernel
def t179819 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179819_ok : checkTreeNode 11 72 12 [4,10,7,1,0,6,9,0,2,3] [11] [] t179819 = true := by
  decide +kernel
def t179818 : CertTree := (.conflictDup 3 6 7 10)
theorem t179818_ok : checkTreeNode 11 72 12 [4,0,7,1,9,6,0,11,2,3] [] [] t179818 = true := by
  decide +kernel
def t179817 : CertTree := (.conflictDup 2 5 5 7)
theorem t179817_ok : checkTreeNode 11 72 12 [4,0,7,1,9,6,11,0,2,3] [] [] t179817 = true := by
  decide +kernel
def t179816 : CertTree := (.conflictDup 0 2 4 6)
theorem t179816_ok : checkTreeNode 11 72 12 [4,11,7,1,9,6,0,0,2,3] [] [] t179816 = true := by
  decide +kernel
def t179815 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t179815_ok : checkTreeNode 11 72 12 [4,0,7,1,9,6,0,0,2,3] [11] [] t179815 = true := by
  decide +kernel
def t179814 : CertTree := (.conflictDup 0 4 6 8)
theorem t179814_ok : checkTreeNode 11 72 12 [4,9,7,1,0,6,11,10,2,3] [] [] t179814 = true := by
  decide +kernel
def t179813 : CertTree := (.conflictDup 3 5 7 9)
theorem t179813_ok : checkTreeNode 11 72 12 [4,9,7,1,11,6,0,10,2,3] [] [] t179813 = true := by
  decide +kernel
def t179812 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t179812_ok : checkTreeNode 11 72 12 [4,9,7,1,0,6,0,10,2,3] [11] [] t179812 = true := by
  decide +kernel
def t179811 : CertTree := (.branch false t204967 [(2,t204968),(4,t204969)])
theorem t179811_ok : checkTreeNode 11 72 12 [4,7,0,1,0,6,9,8,2,3] [] [] t179811 = true := by
  dsimp only [t179811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204967_ok,t204968_ok,t204969_ok]
  decide +kernel
def t179810 : CertTree := (.branch false t204964 [(2,t204965),(7,t204966)])
theorem t179810_ok : checkTreeNode 11 72 12 [4,7,0,1,9,6,8,0,2,3] [] [] t179810 = true := by
  dsimp only [t179810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204964_ok,t204965_ok,t204966_ok]
  decide +kernel
def t179809 : CertTree := (.branch false t204961 [(4,t204962),(7,t204963)])
theorem t179809_ok : checkTreeNode 11 72 12 [4,7,9,1,0,6,8,0,2,3] [] [] t179809 = true := by
  dsimp only [t179809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204961_ok,t204962_ok,t204963_ok]
  decide +kernel
def t179808 : CertTree := (.branch false t204958 [(2,t204959),(7,t204960)])
theorem t179808_ok : checkTreeNode 11 72 12 [4,7,0,1,8,6,10,0,2,3] [] [] t179808 = true := by
  dsimp only [t179808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204958_ok,t204959_ok,t204960_ok]
  decide +kernel
def t179807 : CertTree := (.conflictDup 4 6 6 8)
theorem t179807_ok : checkTreeNode 11 72 12 [4,0,0,1,6,11,9,8,2,3] [] [] t179807 = true := by
  decide +kernel
def t179806 : CertTree := (.dual 1 [(1,p 0x63181084)] [])
theorem t179806_ok : checkTreeNode 11 72 12 [4,0,11,1,6,0,9,8,2,3] [] [] t179806 = true := by
  decide +kernel
def t179805 : CertTree := (.branch false t204955 [(2,t204956),(5,t204957)])
theorem t179805_ok : checkTreeNode 11 72 12 [4,11,0,1,6,0,9,8,2,3] [] [] t179805 = true := by
  dsimp only [t179805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204955_ok,t204956_ok,t204957_ok]
  decide +kernel
def t179804 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t179804_ok : checkTreeNode 11 72 12 [4,0,0,1,6,0,9,8,2,3] [11] [] t179804 = true := by
  decide +kernel
def t179803 : CertTree := (.conflictDup 3 6 7 10)
theorem t179803_ok : checkTreeNode 11 72 12 [4,10,0,1,6,9,8,11,2,3] [] [] t179803 = true := by
  decide +kernel
def t179802 : CertTree := (.dual 13 [(1,p 0x54a41c420c),(1,p 0x2a520e)] [])
theorem t179802_ok : checkTreeNode 11 72 12 [4,10,11,1,6,9,8,0,2,3] [] [] t179802 = true := by
  decide +kernel
def t179801 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179801_ok : checkTreeNode 11 72 12 [4,10,0,1,6,9,8,0,2,3] [11] [] t179801 = true := by
  decide +kernel
def t179800 : CertTree := (.conflictDup 2 5 7 10)
theorem t179800_ok : checkTreeNode 11 72 12 [4,0,9,1,6,0,8,11,2,3] [] [] t179800 = true := by
  decide +kernel
def t179799 : CertTree := (.dual 13 [(1,p 0x2a520e2106162082),(1,p 0x152907122082)] [])
theorem t179799_ok : checkTreeNode 11 72 12 [4,0,9,1,6,11,8,0,2,3] [] [] t179799 = true := by
  decide +kernel
def t179798 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t179798_ok : checkTreeNode 11 72 12 [4,11,9,1,6,0,8,0,2,3] [] [] t179798 = true := by
  decide +kernel
def t179797 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t179797_ok : checkTreeNode 11 72 12 [4,0,9,1,6,0,8,0,2,3] [11] [] t179797 = true := by
  decide +kernel
def t179796 : CertTree := (.conflictDup 3 6 6 8)
theorem t179796_ok : checkTreeNode 11 72 12 [4,9,0,1,6,11,8,10,2,3] [] [] t179796 = true := by
  decide +kernel
def t179795 : CertTree := (.conflictDup 2 4 7 9)
theorem t179795_ok : checkTreeNode 11 72 12 [4,9,11,1,6,0,8,10,2,3] [] [] t179795 = true := by
  decide +kernel
def t179794 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179794_ok : checkTreeNode 11 72 12 [4,9,0,1,6,0,8,10,2,3] [11] [] t179794 = true := by
  decide +kernel
def t179793 : CertTree := (.conflictDup 4 6 7 10)
theorem t179793_ok : checkTreeNode 11 72 12 [4,9,0,1,6,10,8,11,2,3] [] [] t179793 = true := by
  decide +kernel
def t179792 : CertTree := (.conflictDup 2 5 5 7)
theorem t179792_ok : checkTreeNode 11 72 12 [4,9,11,1,6,10,8,0,2,3] [] [] t179792 = true := by
  decide +kernel
def t179791 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179791_ok : checkTreeNode 11 72 12 [4,9,0,1,6,10,8,0,2,3] [11] [] t179791 = true := by
  decide +kernel
def t179790 : CertTree := (.conflictDup 0 2 7 9)
theorem t179790_ok : checkTreeNode 11 72 12 [4,9,0,1,6,8,10,11,2,3] [] [] t179790 = true := by
  decide +kernel
def t179789 : CertTree := (.conflictDup 2 5 5 7)
theorem t179789_ok : checkTreeNode 11 72 12 [4,9,11,1,6,8,10,0,2,3] [] [] t179789 = true := by
  decide +kernel
def t179788 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179788_ok : checkTreeNode 11 72 12 [4,9,0,1,6,8,10,0,2,3] [11] [] t179788 = true := by
  decide +kernel
def t179787 : CertTree := (.advance 0 2 t204954)
theorem t179787_ok : checkTreeNode 11 72 12 [4,8,0,1,6,0,10,9,2,3] [] [] t179787 = true := by
  dsimp only [t179787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204954_ok]
  decide +kernel
def t179786 : CertTree := (.conflictDup 4 6 7 10)
theorem t179786_ok : checkTreeNode 11 72 12 [4,8,0,1,6,10,9,11,2,3] [] [] t179786 = true := by
  decide +kernel
def t179785 : CertTree := (.conflictDup 1 3 5 7)
theorem t179785_ok : checkTreeNode 11 72 12 [4,8,11,1,6,10,9,0,2,3] [] [] t179785 = true := by
  decide +kernel
def t179784 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179784_ok : checkTreeNode 11 72 12 [4,8,0,1,6,10,9,0,2,3] [11] [] t179784 = true := by
  decide +kernel
def t179783 : CertTree := (.conflictDup 3 6 7 10)
theorem t179783_ok : checkTreeNode 11 72 12 [4,8,0,1,6,9,10,11,2,3] [] [] t179783 = true := by
  decide +kernel
def t179782 : CertTree := (.conflictDup 1 3 5 7)
theorem t179782_ok : checkTreeNode 11 72 12 [4,8,11,1,6,9,10,0,2,3] [] [] t179782 = true := by
  decide +kernel
def t179781 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179781_ok : checkTreeNode 11 72 12 [4,8,0,1,6,9,10,0,2,3] [11] [] t179781 = true := by
  decide +kernel
def t146104 : CertTree := (.conflictDup 3 6 7 10)
theorem t146104_ok : checkTreeNode 11 72 11 [4,0,0,1,8,6,7,10,2,3] [] [] t146104 = true := by
  decide +kernel
def t146103 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146103_ok : checkTreeNode 11 72 11 [4,0,10,1,8,6,7,0,2,3] [] [] t146103 = true := by
  decide +kernel
def t146102 : CertTree := (.conflictDup 0 2 4 6)
theorem t146102_ok : checkTreeNode 11 72 11 [4,10,0,1,8,6,7,0,2,3] [] [] t146102 = true := by
  decide +kernel
def t146101 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146101_ok : checkTreeNode 11 72 11 [4,0,0,1,8,6,7,0,2,3] [10] [] t146101 = true := by
  decide +kernel
def t146100 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t146100_ok : checkTreeNode 11 72 11 [4,0,8,1,0,6,7,10,2,3] [] [] t146100 = true := by
  decide +kernel
def t146099 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146099_ok : checkTreeNode 11 72 11 [4,0,8,1,10,6,7,0,2,3] [] [] t146099 = true := by
  decide +kernel
def t146098 : CertTree := (.branch false t179828 [(4,t179829),(7,t179830)])
theorem t146098_ok : checkTreeNode 11 72 11 [4,10,8,1,0,6,7,0,2,3] [] [] t146098 = true := by
  dsimp only [t146098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179828_ok,t179829_ok,t179830_ok]
  decide +kernel
def t146097 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146097_ok : checkTreeNode 11 72 11 [4,0,8,1,0,6,7,0,2,3] [10] [] t146097 = true := by
  decide +kernel
def t146096 : CertTree := (.branch false t179825 [(2,t179826),(7,t179827)])
theorem t146096_ok : checkTreeNode 11 72 11 [4,8,0,1,9,6,7,0,2,3] [] [] t146096 = true := by
  dsimp only [t146096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179825_ok,t179826_ok,t179827_ok]
  decide +kernel
def t146095 : CertTree := (.branch false t179822 [(4,t179823),(7,t179824)])
theorem t146095_ok : checkTreeNode 11 72 11 [4,8,9,1,0,6,7,0,2,3] [] [] t146095 = true := by
  dsimp only [t146095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179822_ok,t179823_ok,t179824_ok]
  decide +kernel
def t146094 : CertTree := (.conflictDup 5 7 7 10)
theorem t146094_ok : checkTreeNode 11 72 11 [4,0,0,1,7,6,9,10,2,3] [] [] t146094 = true := by
  decide +kernel
def t146093 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146093_ok : checkTreeNode 11 72 11 [4,0,10,1,7,6,9,0,2,3] [] [] t146093 = true := by
  decide +kernel
def t146092 : CertTree := (.conflictDup 0 2 3 6)
theorem t146092_ok : checkTreeNode 11 72 11 [4,10,0,1,7,6,9,0,2,3] [] [] t146092 = true := by
  decide +kernel
def t146091 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146091_ok : checkTreeNode 11 72 11 [4,0,0,1,7,6,9,0,2,3] [10] [] t146091 = true := by
  decide +kernel
def t146090 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t146090_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,10,9,2,3] [] [] t146090 = true := by
  decide +kernel
def t146089 : CertTree := (.conflictDup 3 5 7 9)
theorem t146089_ok : checkTreeNode 11 72 11 [4,0,7,1,10,6,0,9,2,3] [] [] t146089 = true := by
  decide +kernel
def t146088 : CertTree := (.conflictDup 0 2 7 10)
theorem t146088_ok : checkTreeNode 11 72 11 [4,10,7,1,0,6,0,9,2,3] [] [] t146088 = true := by
  decide +kernel
def t146087 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146087_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,0,9,2,3] [10] [] t146087 = true := by
  decide +kernel
def t146086 : CertTree := (.conflictDup 5 7 7 10)
theorem t146086_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,9,10,2,3] [] [] t146086 = true := by
  decide +kernel
def t146085 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146085_ok : checkTreeNode 11 72 11 [4,0,7,1,10,6,9,0,2,3] [] [] t146085 = true := by
  decide +kernel
def t146084 : CertTree := (.branch false t179819 [(4,t179820),(7,t179821)])
theorem t146084_ok : checkTreeNode 11 72 11 [4,10,7,1,0,6,9,0,2,3] [] [] t146084 = true := by
  dsimp only [t146084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179819_ok,t179820_ok,t179821_ok]
  decide +kernel
def t146083 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146083_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,9,0,2,3] [10] [] t146083 = true := by
  decide +kernel
def t146082 : CertTree := (.branch false t179815 [(1,t179816),(6,t179817),(7,t179818)])
theorem t146082_ok : checkTreeNode 11 72 11 [4,0,7,1,9,6,0,0,2,3] [] [] t146082 = true := by
  dsimp only [t146082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179815_ok,t179816_ok,t179817_ok,t179818_ok]
  decide +kernel
def t146081 : CertTree := (.branch false t179812 [(4,t179813),(6,t179814)])
theorem t146081_ok : checkTreeNode 11 72 11 [4,9,7,1,0,6,0,10,2,3] [] [] t146081 = true := by
  dsimp only [t146081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179812_ok,t179813_ok,t179814_ok]
  decide +kernel
def t146080 : CertTree := (.conflictDup 1 3 5 7)
theorem t146080_ok : checkTreeNode 11 72 11 [4,9,7,1,0,6,10,0,2,3] [] [] t146080 = true := by
  decide +kernel
def t146079 : CertTree := (.conflictDup 1 3 4 6)
theorem t146079_ok : checkTreeNode 11 72 11 [4,9,7,1,10,6,0,0,2,3] [] [] t146079 = true := by
  decide +kernel
def t146078 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146078_ok : checkTreeNode 11 72 11 [4,9,7,1,0,6,0,0,2,3] [10] [] t146078 = true := by
  decide +kernel
def t146077 : CertTree := (.advance 0 2 t179811)
theorem t146077_ok : checkTreeNode 11 72 11 [4,7,0,1,0,6,9,8,2,3] [] [] t146077 = true := by
  dsimp only [t146077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179811_ok]
  decide +kernel
def t146076 : CertTree := (.advance 0 2 t179810)
theorem t146076_ok : checkTreeNode 11 72 11 [4,7,0,1,9,6,8,0,2,3] [] [] t146076 = true := by
  dsimp only [t146076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179810_ok]
  decide +kernel
def t146075 : CertTree := (.advance 0 2 t179809)
theorem t146075_ok : checkTreeNode 11 72 11 [4,7,9,1,0,6,8,0,2,3] [] [] t146075 = true := by
  dsimp only [t146075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179809_ok]
  decide +kernel
def t146074 : CertTree := (.conflictDup 3 6 7 10)
theorem t146074_ok : checkTreeNode 11 72 11 [4,7,0,1,8,6,0,10,2,3] [] [] t146074 = true := by
  decide +kernel
def t146073 : CertTree := (.advance 0 2 t179808)
theorem t146073_ok : checkTreeNode 11 72 11 [4,7,0,1,8,6,10,0,2,3] [] [] t146073 = true := by
  dsimp only [t146073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179808_ok]
  decide +kernel
def t146072 : CertTree := (.conflictDup 0 2 2 4)
theorem t146072_ok : checkTreeNode 11 72 11 [4,7,10,1,8,6,0,0,2,3] [] [] t146072 = true := by
  decide +kernel
def t146071 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t146071_ok : checkTreeNode 11 72 11 [4,7,0,1,8,6,0,0,2,3] [10] [] t146071 = true := by
  decide +kernel
def t146070 : CertTree := (.conflictDup 1 3 7 10)
theorem t146070_ok : checkTreeNode 11 72 11 [4,7,8,1,0,6,0,10,2,3] [] [] t146070 = true := by
  decide +kernel
def t146069 : CertTree := (.conflictDup 1 4 5 7)
theorem t146069_ok : checkTreeNode 11 72 11 [4,7,8,1,0,6,10,0,2,3] [] [] t146069 = true := by
  decide +kernel
def t146068 : CertTree := (.conflictDup 1 4 4 6)
theorem t146068_ok : checkTreeNode 11 72 11 [4,7,8,1,10,6,0,0,2,3] [] [] t146068 = true := by
  decide +kernel
def t146067 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146067_ok : checkTreeNode 11 72 11 [4,7,8,1,0,6,0,0,2,3] [10] [] t146067 = true := by
  decide +kernel
def t146066 : CertTree := (.branch false t179804 [(1,t179805),(2,t179806),(5,t179807)])
theorem t146066_ok : checkTreeNode 11 72 11 [4,0,0,1,6,0,9,8,2,3] [] [] t146066 = true := by
  dsimp only [t146066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179804_ok,t179805_ok,t179806_ok,t179807_ok]
  decide +kernel
def t146065 : CertTree := (.conflictDup 3 6 6 8)
theorem t146065_ok : checkTreeNode 11 72 11 [4,0,0,1,6,10,8,9,2,3] [] [] t146065 = true := by
  decide +kernel
def t146064 : CertTree := (.conflictDup 2 4 7 9)
theorem t146064_ok : checkTreeNode 11 72 11 [4,0,10,1,6,0,8,9,2,3] [] [] t146064 = true := by
  decide +kernel
def t146063 : CertTree := (.conflictDup 0 2 7 10)
theorem t146063_ok : checkTreeNode 11 72 11 [4,10,0,1,6,0,8,9,2,3] [] [] t146063 = true := by
  decide +kernel
def t146062 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146062_ok : checkTreeNode 11 72 11 [4,0,0,1,6,0,8,9,2,3] [10] [] t146062 = true := by
  decide +kernel
def t146061 : CertTree := (.conflictDup 4 6 7 10)
theorem t146061_ok : checkTreeNode 11 72 11 [4,0,0,1,6,9,8,10,2,3] [] [] t146061 = true := by
  decide +kernel
def t146060 : CertTree := (.conflictDup 2 5 5 7)
theorem t146060_ok : checkTreeNode 11 72 11 [4,0,10,1,6,9,8,0,2,3] [] [] t146060 = true := by
  decide +kernel
def t146059 : CertTree := (.branch false t179801 [(2,t179802),(7,t179803)])
theorem t146059_ok : checkTreeNode 11 72 11 [4,10,0,1,6,9,8,0,2,3] [] [] t146059 = true := by
  dsimp only [t146059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179801_ok,t179802_ok,t179803_ok]
  decide +kernel
def t146058 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146058_ok : checkTreeNode 11 72 11 [4,0,0,1,6,9,8,0,2,3] [10] [] t146058 = true := by
  decide +kernel
def t146057 : CertTree := (.branch false t179797 [(1,t179798),(5,t179799),(7,t179800)])
theorem t146057_ok : checkTreeNode 11 72 11 [4,0,9,1,6,0,8,0,2,3] [] [] t146057 = true := by
  dsimp only [t146057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179797_ok,t179798_ok,t179799_ok,t179800_ok]
  decide +kernel
def t146056 : CertTree := (.branch false t179794 [(2,t179795),(5,t179796)])
theorem t146056_ok : checkTreeNode 11 72 11 [4,9,0,1,6,0,8,10,2,3] [] [] t146056 = true := by
  dsimp only [t146056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179794_ok,t179795_ok,t179796_ok]
  decide +kernel
def t146055 : CertTree := (.branch false t179791 [(2,t179792),(7,t179793)])
theorem t146055_ok : checkTreeNode 11 72 11 [4,9,0,1,6,10,8,0,2,3] [] [] t146055 = true := by
  dsimp only [t146055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179791_ok,t179792_ok,t179793_ok]
  decide +kernel
def t146054 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t146054_ok : checkTreeNode 11 72 11 [4,9,10,1,6,0,8,0,2,3] [] [] t146054 = true := by
  decide +kernel
def t146053 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146053_ok : checkTreeNode 11 72 11 [4,9,0,1,6,0,8,0,2,3] [10] [] t146053 = true := by
  decide +kernel
def t146052 : CertTree := (.conflictDup 3 6 7 10)
theorem t146052_ok : checkTreeNode 11 72 11 [4,0,0,1,6,8,9,10,2,3] [] [] t146052 = true := by
  decide +kernel
def t146051 : CertTree := (.conflictDup 2 5 5 7)
theorem t146051_ok : checkTreeNode 11 72 11 [4,0,10,1,6,8,9,0,2,3] [] [] t146051 = true := by
  decide +kernel
def t146050 : CertTree := (.conflictDup 0 2 4 6)
theorem t146050_ok : checkTreeNode 11 72 11 [4,10,0,1,6,8,9,0,2,3] [] [] t146050 = true := by
  decide +kernel
def t146049 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146049_ok : checkTreeNode 11 72 11 [4,0,0,1,6,8,9,0,2,3] [10] [] t146049 = true := by
  decide +kernel
def t146048 : CertTree := (.conflictDup 3 6 7 10)
theorem t146048_ok : checkTreeNode 11 72 11 [4,9,0,1,6,8,0,10,2,3] [] [] t146048 = true := by
  decide +kernel
def t146047 : CertTree := (.branch false t179788 [(2,t179789),(7,t179790)])
theorem t146047_ok : checkTreeNode 11 72 11 [4,9,0,1,6,8,10,0,2,3] [] [] t146047 = true := by
  dsimp only [t146047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179788_ok,t179789_ok,t179790_ok]
  decide +kernel
def t146046 : CertTree := (.dual 10000 [(1111,p 0x2aa8e730739439c8),(556,p 0x2a39ce),(1666,p 0x2239ce)] [])
theorem t146046_ok : checkTreeNode 11 72 11 [4,9,10,1,6,8,0,0,2,3] [] [] t146046 = true := by
  decide +kernel
def t146045 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t146045_ok : checkTreeNode 11 72 11 [4,9,0,1,6,8,0,0,2,3] [10] [] t146045 = true := by
  decide +kernel
def t146044 : CertTree := (.advance 7 9 t179787)
theorem t146044_ok : checkTreeNode 11 72 11 [4,8,0,1,6,0,10,9,2,3] [] [] t146044 = true := by
  dsimp only [t146044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179787_ok]
  decide +kernel
def t146043 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t146043_ok : checkTreeNode 11 72 11 [4,8,0,1,6,10,0,9,2,3] [] [] t146043 = true := by
  decide +kernel
def t146042 : CertTree := (.conflictDup 2 4 7 9)
theorem t146042_ok : checkTreeNode 11 72 11 [4,8,10,1,6,0,0,9,2,3] [] [] t146042 = true := by
  decide +kernel
def t146041 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t146041_ok : checkTreeNode 11 72 11 [4,8,0,1,6,0,0,9,2,3] [10] [] t146041 = true := by
  decide +kernel
def t146040 : CertTree := (.conflictDup 0 2 7 9)
theorem t146040_ok : checkTreeNode 11 72 11 [4,8,0,1,6,0,9,10,2,3] [] [] t146040 = true := by
  decide +kernel
def t146039 : CertTree := (.branch false t179784 [(2,t179785),(7,t179786)])
theorem t146039_ok : checkTreeNode 11 72 11 [4,8,0,1,6,10,9,0,2,3] [] [] t146039 = true := by
  dsimp only [t146039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179784_ok,t179785_ok,t179786_ok]
  decide +kernel
def t146038 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t146038_ok : checkTreeNode 11 72 11 [4,8,10,1,6,0,9,0,2,3] [] [] t146038 = true := by
  decide +kernel
def t146037 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146037_ok : checkTreeNode 11 72 11 [4,8,0,1,6,0,9,0,2,3] [10] [] t146037 = true := by
  decide +kernel
def t146036 : CertTree := (.conflictDup 4 6 7 10)
theorem t146036_ok : checkTreeNode 11 72 11 [4,8,0,1,6,9,0,10,2,3] [] [] t146036 = true := by
  decide +kernel
def t146035 : CertTree := (.branch false t179781 [(2,t179782),(7,t179783)])
theorem t146035_ok : checkTreeNode 11 72 11 [4,8,0,1,6,9,10,0,2,3] [] [] t146035 = true := by
  dsimp only [t146035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179781_ok,t179782_ok,t179783_ok]
  decide +kernel
def t146034 : CertTree := (.dual 10000 [(1111,p 0x2aa8e730739439c8),(556,p 0x2a39ce),(1666,p 0x2239ce)] [])
theorem t146034_ok : checkTreeNode 11 72 11 [4,8,10,1,6,9,0,0,2,3] [] [] t146034 = true := by
  decide +kernel
def t146033 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t146033_ok : checkTreeNode 11 72 11 [4,8,0,1,6,9,0,0,2,3] [10] [] t146033 = true := by
  decide +kernel
def t106967 : CertTree := (.branch false t146101 [(1,t146102),(2,t146103),(7,t146104)])
theorem t106967_ok : checkTreeNode 11 72 10 [4,0,0,1,8,6,7,0,2,3] [] [] t106967 = true := by
  dsimp only [t106967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146101_ok,t146102_ok,t146103_ok,t146104_ok]
  decide +kernel
def t106966 : CertTree := (.branch false t146097 [(1,t146098),(4,t146099),(7,t146100)])
theorem t106966_ok : checkTreeNode 11 72 10 [4,0,8,1,0,6,7,0,2,3] [] [] t106966 = true := by
  dsimp only [t106966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146097_ok,t146098_ok,t146099_ok,t146100_ok]
  decide +kernel
def t106965 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106965_ok : checkTreeNode 11 72 10 [4,8,0,1,0,6,7,9,2,3] [] [] t106965 = true := by
  decide +kernel
def t106964 : CertTree := (.advance 3 5 t146096)
theorem t106964_ok : checkTreeNode 11 72 10 [4,8,0,1,9,6,7,0,2,3] [] [] t106964 = true := by
  dsimp only [t106964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146096_ok]
  decide +kernel
def t106963 : CertTree := (.advance 2 4 t146095)
theorem t106963_ok : checkTreeNode 11 72 10 [4,8,9,1,0,6,7,0,2,3] [] [] t106963 = true := by
  dsimp only [t106963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146095_ok]
  decide +kernel
def t106962 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106962_ok : checkTreeNode 11 72 10 [4,8,0,1,0,6,7,0,2,3] [9] [] t106962 = true := by
  decide +kernel
def t106961 : CertTree := (.conflictDup 3 6 7 10)
theorem t106961_ok : checkTreeNode 11 72 10 [4,0,0,1,7,6,0,9,2,3] [] [] t106961 = true := by
  decide +kernel
def t106960 : CertTree := (.branch false t146091 [(1,t146092),(2,t146093),(7,t146094)])
theorem t106960_ok : checkTreeNode 11 72 10 [4,0,0,1,7,6,9,0,2,3] [] [] t106960 = true := by
  dsimp only [t106960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146091_ok,t146092_ok,t146093_ok,t146094_ok]
  decide +kernel
def t106959 : CertTree := (.dual 33 [(1,p 0x1554839839ca1ce4162882),(2,p 0x1554839839ca1ce4162082),(1,p 0x1554739839ca1ce4162082),(2,p 0x151ce70a1082)] [])
theorem t106959_ok : checkTreeNode 11 72 10 [4,0,9,1,7,6,0,0,2,3] [] [] t106959 = true := by
  decide +kernel
def t106958 : CertTree := (.conflictDup 0 2 4 6)
theorem t106958_ok : checkTreeNode 11 72 10 [4,9,0,1,7,6,0,0,2,3] [] [] t106958 = true := by
  decide +kernel
def t106957 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t106957_ok : checkTreeNode 11 72 10 [4,0,0,1,7,6,0,0,2,3] [9] [] t106957 = true := by
  decide +kernel
def t106956 : CertTree := (.branch false t146087 [(1,t146088),(4,t146089),(6,t146090)])
theorem t106956_ok : checkTreeNode 11 72 10 [4,0,7,1,0,6,0,9,2,3] [] [] t106956 = true := by
  dsimp only [t106956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146087_ok,t146088_ok,t146089_ok,t146090_ok]
  decide +kernel
def t106955 : CertTree := (.branch false t146083 [(1,t146084),(4,t146085),(7,t146086)])
theorem t106955_ok : checkTreeNode 11 72 10 [4,0,7,1,0,6,9,0,2,3] [] [] t106955 = true := by
  dsimp only [t106955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146083_ok,t146084_ok,t146085_ok,t146086_ok]
  decide +kernel
def t106954 : CertTree := (.advance 3 5 t146082)
theorem t106954_ok : checkTreeNode 11 72 10 [4,0,7,1,9,6,0,0,2,3] [] [] t106954 = true := by
  dsimp only [t106954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146082_ok]
  decide +kernel
def t106953 : CertTree := (.branch false t146078 [(4,t146079),(6,t146080),(7,t146081)])
theorem t106953_ok : checkTreeNode 11 72 10 [4,9,7,1,0,6,0,0,2,3] [] [] t106953 = true := by
  dsimp only [t106953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146078_ok,t146079_ok,t146080_ok,t146081_ok]
  decide +kernel
def t106952 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106952_ok : checkTreeNode 11 72 10 [4,0,7,1,0,6,0,0,2,3] [9] [] t106952 = true := by
  decide +kernel
def t106951 : CertTree := (.advance 7 9 t146077)
theorem t106951_ok : checkTreeNode 11 72 10 [4,7,0,1,0,6,9,8,2,3] [] [] t106951 = true := by
  dsimp only [t106951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146077_ok]
  decide +kernel
def t106950 : CertTree := (.conflictDup 3 5 7 9)
theorem t106950_ok : checkTreeNode 11 72 10 [4,7,0,1,9,6,0,8,2,3] [] [] t106950 = true := by
  decide +kernel
def t106949 : CertTree := (.conflictDup 2 4 7 9)
theorem t106949_ok : checkTreeNode 11 72 10 [4,7,9,1,0,6,0,8,2,3] [] [] t106949 = true := by
  decide +kernel
def t106948 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106948_ok : checkTreeNode 11 72 10 [4,7,0,1,0,6,0,8,2,3] [9] [] t106948 = true := by
  decide +kernel
def t106947 : CertTree := (.conflictDup 5 7 7 10)
theorem t106947_ok : checkTreeNode 11 72 10 [4,7,0,1,0,6,8,9,2,3] [] [] t106947 = true := by
  decide +kernel
def t106946 : CertTree := (.advance 3 5 t146076)
theorem t106946_ok : checkTreeNode 11 72 10 [4,7,0,1,9,6,8,0,2,3] [] [] t106946 = true := by
  dsimp only [t106946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146076_ok]
  decide +kernel
def t106945 : CertTree := (.advance 2 4 t146075)
theorem t106945_ok : checkTreeNode 11 72 10 [4,7,9,1,0,6,8,0,2,3] [] [] t106945 = true := by
  dsimp only [t106945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146075_ok]
  decide +kernel
def t106944 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106944_ok : checkTreeNode 11 72 10 [4,7,0,1,0,6,8,0,2,3] [9] [] t106944 = true := by
  decide +kernel
def t106943 : CertTree := (.branch false t146071 [(2,t146072),(6,t146073),(7,t146074)])
theorem t106943_ok : checkTreeNode 11 72 10 [4,7,0,1,8,6,0,0,2,3] [] [] t106943 = true := by
  dsimp only [t106943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146071_ok,t146072_ok,t146073_ok,t146074_ok]
  decide +kernel
def t106942 : CertTree := (.branch false t146067 [(4,t146068),(6,t146069),(7,t146070)])
theorem t106942_ok : checkTreeNode 11 72 10 [4,7,8,1,0,6,0,0,2,3] [] [] t106942 = true := by
  dsimp only [t106942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146067_ok,t146068_ok,t146069_ok,t146070_ok]
  decide +kernel
def t106941 : CertTree := (.advance 7 9 t146066)
theorem t106941_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,9,8,2,3] [] [] t106941 = true := by
  dsimp only [t106941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146066_ok]
  decide +kernel
def t106940 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t106940_ok : checkTreeNode 11 72 10 [4,0,0,1,6,9,0,8,2,3] [] [] t106940 = true := by
  decide +kernel
def t106939 : CertTree := (.conflictDup 2 4 7 9)
theorem t106939_ok : checkTreeNode 11 72 10 [4,0,9,1,6,0,0,8,2,3] [] [] t106939 = true := by
  decide +kernel
def t106938 : CertTree := (.conflictDup 0 2 7 10)
theorem t106938_ok : checkTreeNode 11 72 10 [4,9,0,1,6,0,0,8,2,3] [] [] t106938 = true := by
  decide +kernel
def t106937 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t106937_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,0,8,2,3] [9] [] t106937 = true := by
  decide +kernel
def t106936 : CertTree := (.branch false t146062 [(1,t146063),(2,t146064),(5,t146065)])
theorem t106936_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,8,9,2,3] [] [] t106936 = true := by
  dsimp only [t106936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146062_ok,t146063_ok,t146064_ok,t146065_ok]
  decide +kernel
def t106935 : CertTree := (.branch false t146058 [(1,t146059),(2,t146060),(7,t146061)])
theorem t106935_ok : checkTreeNode 11 72 10 [4,0,0,1,6,9,8,0,2,3] [] [] t106935 = true := by
  dsimp only [t106935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146058_ok,t146059_ok,t146060_ok,t146061_ok]
  decide +kernel
def t106934 : CertTree := (.advance 2 4 t146057)
theorem t106934_ok : checkTreeNode 11 72 10 [4,0,9,1,6,0,8,0,2,3] [] [] t106934 = true := by
  dsimp only [t106934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146057_ok]
  decide +kernel
def t106933 : CertTree := (.branch false t146053 [(2,t146054),(5,t146055),(7,t146056)])
theorem t106933_ok : checkTreeNode 11 72 10 [4,9,0,1,6,0,8,0,2,3] [] [] t106933 = true := by
  dsimp only [t106933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146053_ok,t146054_ok,t146055_ok,t146056_ok]
  decide +kernel
def t106932 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t106932_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,8,0,2,3] [9] [] t106932 = true := by
  decide +kernel
def t106931 : CertTree := (.conflictDup 4 6 7 10)
theorem t106931_ok : checkTreeNode 11 72 10 [4,0,0,1,6,8,0,9,2,3] [] [] t106931 = true := by
  decide +kernel
def t106930 : CertTree := (.branch false t146049 [(1,t146050),(2,t146051),(7,t146052)])
theorem t106930_ok : checkTreeNode 11 72 10 [4,0,0,1,6,8,9,0,2,3] [] [] t106930 = true := by
  dsimp only [t106930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146049_ok,t146050_ok,t146051_ok,t146052_ok]
  decide +kernel
def t106929 : CertTree := (.dual 33 [(1,p 0x1554839839ca1ce4162882),(2,p 0x1554839839ca1ce4162082),(1,p 0x1554739839ca1ce4162082),(2,p 0x151ce70a1082)] [])
theorem t106929_ok : checkTreeNode 11 72 10 [4,0,9,1,6,8,0,0,2,3] [] [] t106929 = true := by
  decide +kernel
def t106928 : CertTree := (.branch false t146045 [(2,t146046),(6,t146047),(7,t146048)])
theorem t106928_ok : checkTreeNode 11 72 10 [4,9,0,1,6,8,0,0,2,3] [] [] t106928 = true := by
  dsimp only [t106928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146045_ok,t146046_ok,t146047_ok,t146048_ok]
  decide +kernel
def t106927 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t106927_ok : checkTreeNode 11 72 10 [4,0,0,1,6,8,0,0,2,3] [9] [] t106927 = true := by
  decide +kernel
def t106926 : CertTree := (.branch false t146041 [(2,t146042),(5,t146043),(6,t146044)])
theorem t106926_ok : checkTreeNode 11 72 10 [4,8,0,1,6,0,0,9,2,3] [] [] t106926 = true := by
  dsimp only [t106926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146041_ok,t146042_ok,t146043_ok,t146044_ok]
  decide +kernel
def t106925 : CertTree := (.branch false t146037 [(2,t146038),(5,t146039),(7,t146040)])
theorem t106925_ok : checkTreeNode 11 72 10 [4,8,0,1,6,0,9,0,2,3] [] [] t106925 = true := by
  dsimp only [t106925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146037_ok,t146038_ok,t146039_ok,t146040_ok]
  decide +kernel
def t106924 : CertTree := (.branch false t146033 [(2,t146034),(6,t146035),(7,t146036)])
theorem t106924_ok : checkTreeNode 11 72 10 [4,8,0,1,6,9,0,0,2,3] [] [] t106924 = true := by
  dsimp only [t106924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146033_ok,t146034_ok,t146035_ok,t146036_ok]
  decide +kernel
def t106923 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t106923_ok : checkTreeNode 11 72 10 [4,8,9,1,6,0,0,0,2,3] [] [] t106923 = true := by
  decide +kernel
def t106922 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106922_ok : checkTreeNode 11 72 10 [4,8,0,1,6,0,0,0,2,3] [9] [] t106922 = true := by
  decide +kernel
def t67616 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t67616_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,8,7,2,3] [] [] t67616 = true := by
  decide +kernel
def t67615 : CertTree := (.conflictDup 3 5 7 9)
theorem t67615_ok : checkTreeNode 11 72 9 [4,0,0,1,8,6,0,7,2,3] [] [] t67615 = true := by
  decide +kernel
def t67614 : CertTree := (.conflictDup 2 4 7 9)
theorem t67614_ok : checkTreeNode 11 72 9 [4,0,8,1,0,6,0,7,2,3] [] [] t67614 = true := by
  decide +kernel
def t67613 : CertTree := (.conflictDup 0 2 7 10)
theorem t67613_ok : checkTreeNode 11 72 9 [4,8,0,1,0,6,0,7,2,3] [] [] t67613 = true := by
  decide +kernel
def t67612 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67612_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,0,7,2,3] [8] [] t67612 = true := by
  decide +kernel
def t67611 : CertTree := (.conflictDup 5 7 7 10)
theorem t67611_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,7,8,2,3] [] [] t67611 = true := by
  decide +kernel
def t67610 : CertTree := (.advance 3 5 t106967)
theorem t67610_ok : checkTreeNode 11 72 9 [4,0,0,1,8,6,7,0,2,3] [] [] t67610 = true := by
  dsimp only [t67610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106967_ok]
  decide +kernel
def t67609 : CertTree := (.advance 2 4 t106966)
theorem t67609_ok : checkTreeNode 11 72 9 [4,0,8,1,0,6,7,0,2,3] [] [] t67609 = true := by
  dsimp only [t67609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106966_ok]
  decide +kernel
def t67608 : CertTree := (.branch false t106962 [(2,t106963),(4,t106964),(7,t106965)])
theorem t67608_ok : checkTreeNode 11 72 9 [4,8,0,1,0,6,7,0,2,3] [] [] t67608 = true := by
  dsimp only [t67608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106962_ok,t106963_ok,t106964_ok,t106965_ok]
  decide +kernel
def t67607 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t67607_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,7,0,2,3] [8] [] t67607 = true := by
  decide +kernel
def t67606 : CertTree := (.branch false t106957 [(1,t106958),(2,t106959),(6,t106960),(7,t106961)])
theorem t67606_ok : checkTreeNode 11 72 9 [4,0,0,1,7,6,0,0,2,3] [] [] t67606 = true := by
  dsimp only [t67606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106957_ok,t106958_ok,t106959_ok,t106960_ok,t106961_ok]
  decide +kernel
def t67605 : CertTree := (.branch false t106952 [(1,t106953),(4,t106954),(6,t106955),(7,t106956)])
theorem t67605_ok : checkTreeNode 11 72 9 [4,0,7,1,0,6,0,0,2,3] [] [] t67605 = true := by
  dsimp only [t67605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106952_ok,t106953_ok,t106954_ok,t106955_ok,t106956_ok]
  decide +kernel
def t67604 : CertTree := (.branch false t106948 [(2,t106949),(4,t106950),(6,t106951)])
theorem t67604_ok : checkTreeNode 11 72 9 [4,7,0,1,0,6,0,8,2,3] [] [] t67604 = true := by
  dsimp only [t67604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106948_ok,t106949_ok,t106950_ok,t106951_ok]
  decide +kernel
def t67603 : CertTree := (.branch false t106944 [(2,t106945),(4,t106946),(7,t106947)])
theorem t67603_ok : checkTreeNode 11 72 9 [4,7,0,1,0,6,8,0,2,3] [] [] t67603 = true := by
  dsimp only [t67603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106944_ok,t106945_ok,t106946_ok,t106947_ok]
  decide +kernel
def t67602 : CertTree := (.advance 3 5 t106943)
theorem t67602_ok : checkTreeNode 11 72 9 [4,7,0,1,8,6,0,0,2,3] [] [] t67602 = true := by
  dsimp only [t67602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106943_ok]
  decide +kernel
def t67601 : CertTree := (.advance 2 4 t106942)
theorem t67601_ok : checkTreeNode 11 72 9 [4,7,8,1,0,6,0,0,2,3] [] [] t67601 = true := by
  dsimp only [t67601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106942_ok]
  decide +kernel
def t67600 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67600_ok : checkTreeNode 11 72 9 [4,7,0,1,0,6,0,0,2,3] [8] [] t67600 = true := by
  decide +kernel
def t67599 : CertTree := (.branch false t106937 [(1,t106938),(2,t106939),(5,t106940),(6,t106941)])
theorem t67599_ok : checkTreeNode 11 72 9 [4,0,0,1,6,0,0,8,2,3] [] [] t67599 = true := by
  dsimp only [t67599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106937_ok,t106938_ok,t106939_ok,t106940_ok,t106941_ok]
  decide +kernel
def t67598 : CertTree := (.branch false t106932 [(1,t106933),(2,t106934),(5,t106935),(7,t106936)])
theorem t67598_ok : checkTreeNode 11 72 9 [4,0,0,1,6,0,8,0,2,3] [] [] t67598 = true := by
  dsimp only [t67598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106932_ok,t106933_ok,t106934_ok,t106935_ok,t106936_ok]
  decide +kernel
def t67597 : CertTree := (.branch false t106927 [(1,t106928),(2,t106929),(6,t106930),(7,t106931)])
theorem t67597_ok : checkTreeNode 11 72 9 [4,0,0,1,6,8,0,0,2,3] [] [] t67597 = true := by
  dsimp only [t67597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106927_ok,t106928_ok,t106929_ok,t106930_ok,t106931_ok]
  decide +kernel
def t67596 : CertTree := (.dual 9999 [(1333,p 0x5553c7314398818c3162082),(667,p 0x153c63181084)] [])
theorem t67596_ok : checkTreeNode 11 72 9 [4,0,8,1,6,0,0,0,2,3] [] [] t67596 = true := by
  decide +kernel
def t67595 : CertTree := (.branch false t106922 [(2,t106923),(5,t106924),(6,t106925),(7,t106926)])
theorem t67595_ok : checkTreeNode 11 72 9 [4,8,0,1,6,0,0,0,2,3] [] [] t67595 = true := by
  dsimp only [t67595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106922_ok,t106923_ok,t106924_ok,t106925_ok,t106926_ok]
  decide +kernel
def t67594 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t67594_ok : checkTreeNode 11 72 9 [4,0,0,1,6,0,0,0,2,3] [8] [] t67594 = true := by
  decide +kernel
def t36151 : CertTree := (.branch false t67612 [(1,t67613),(2,t67614),(4,t67615),(6,t67616)])
theorem t36151_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,0,7,2,3] [] [] t36151 = true := by
  dsimp only [t36151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67612_ok,t67613_ok,t67614_ok,t67615_ok,t67616_ok]
  decide +kernel
def t36150 : CertTree := (.branch false t67607 [(1,t67608),(2,t67609),(4,t67610),(7,t67611)])
theorem t36150_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,7,0,2,3] [] [] t36150 = true := by
  dsimp only [t36150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67607_ok,t67608_ok,t67609_ok,t67610_ok,t67611_ok]
  decide +kernel
def t36149 : CertTree := (.advance 3 5 t67606)
theorem t36149_ok : checkTreeNode 11 72 8 [4,0,0,1,7,6,0,0,2,3] [] [] t36149 = true := by
  dsimp only [t36149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67606_ok]
  decide +kernel
def t36148 : CertTree := (.advance 2 4 t67605)
theorem t36148_ok : checkTreeNode 11 72 8 [4,0,7,1,0,6,0,0,2,3] [] [] t36148 = true := by
  dsimp only [t36148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67605_ok]
  decide +kernel
def t36147 : CertTree := (.branch false t67600 [(2,t67601),(4,t67602),(6,t67603),(7,t67604)])
theorem t36147_ok : checkTreeNode 11 72 8 [4,7,0,1,0,6,0,0,2,3] [] [] t36147 = true := by
  dsimp only [t36147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67600_ok,t67601_ok,t67602_ok,t67603_ok,t67604_ok]
  decide +kernel
def t36146 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36146_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,0,0,2,3] [7] [] t36146 = true := by
  decide +kernel
def t36145 : CertTree := (.branch false t67594 [(1,t67595),(2,t67596),(5,t67597),(6,t67598),(7,t67599)])
theorem t36145_ok : checkTreeNode 11 72 8 [4,0,0,1,6,0,0,0,2,3] [] [] t36145 = true := by
  dsimp only [t36145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67594_ok,t67595_ok,t67596_ok,t67597_ok,t67598_ok,t67599_ok]
  decide +kernel
def t16692 : CertTree := (.branch false t36146 [(1,t36147),(2,t36148),(4,t36149),(6,t36150),(7,t36151)])
theorem t16692_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,0,0,2,3] [] [] t16692 = true := by
  dsimp only [t16692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36146_ok,t36147_ok,t36148_ok,t36149_ok,t36150_ok,t36151_ok]
  decide +kernel
def t16691 : CertTree := (.advance 3 5 t36145)
theorem t16691_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,0,0,2,3] [] [] t16691 = true := by
  dsimp only [t16691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36145_ok]
  decide +kernel
end Pure11L72
