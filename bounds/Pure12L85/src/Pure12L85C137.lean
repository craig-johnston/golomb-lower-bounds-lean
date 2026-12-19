import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210198 : CertTree := (.conflictDup 2 4 8 11)
theorem t210198_ok : checkTreeNode 12 85 17 [1,2,16,4,8,7,10,13,9,5,6] [] [] t210198 = true := by
  decide +kernel
def t210197 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210197_ok : checkTreeNode 12 85 17 [1,2,0,4,8,7,10,13,9,5,6] [16] [] t210197 = true := by
  decide +kernel
def t208131 : CertTree := (.branch false t210197 [(2,t210198)])
theorem t208131_ok : checkTreeNode 12 85 16 [1,2,0,4,8,7,10,13,9,5,6] [] [] t208131 = true := by
  dsimp only [t208131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210197_ok,t210198_ok]
  decide +kernel
def t201621 : CertTree := (.advance 4 6 t208131)
theorem t201621_ok : checkTreeNode 12 85 15 [1,2,0,4,8,7,10,13,9,5,6] [] [] t201621 = true := by
  dsimp only [t201621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208131_ok]
  decide +kernel
def t186569 : CertTree := (.conflictDup 3 7 7 11)
theorem t186569_ok : checkTreeNode 12 85 14 [1,2,0,4,10,9,8,13,7,5,6] [] [] t186569 = true := by
  decide +kernel
def t186568 : CertTree := (.conflictDup 2 4 5 7)
theorem t186568_ok : checkTreeNode 12 85 14 [1,2,13,4,10,9,8,0,7,5,6] [] [] t186568 = true := by
  decide +kernel
def t186567 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186567_ok : checkTreeNode 12 85 14 [1,2,0,4,10,9,8,0,7,5,6] [13] [] t186567 = true := by
  decide +kernel
def t186566 : CertTree := (.advance 8 10 t201621)
theorem t186566_ok : checkTreeNode 12 85 14 [1,2,0,4,8,7,10,13,9,5,6] [] [] t186566 = true := by
  dsimp only [t186566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201621_ok]
  decide +kernel
def t186565 : CertTree := (.conflictDup 0 4 8 11)
theorem t186565_ok : checkTreeNode 12 85 14 [1,2,13,4,8,7,10,0,9,5,6] [] [] t186565 = true := by
  decide +kernel
def t186564 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186564_ok : checkTreeNode 12 85 14 [1,2,0,4,8,7,10,0,9,5,6] [13] [] t186564 = true := by
  decide +kernel
def t157686 : CertTree := (.branch false t186567 [(2,t186568),(7,t186569)])
theorem t157686_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,8,0,7,5,6] [] [] t157686 = true := by
  dsimp only [t157686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186567_ok,t186568_ok,t186569_ok]
  decide +kernel
def t157685 : CertTree := (.conflictDup 3 6 6 8)
theorem t157685_ok : checkTreeNode 12 85 13 [1,2,0,4,10,7,9,12,8,5,6] [] [] t157685 = true := by
  decide +kernel
def t157684 : CertTree := (.conflictDup 0 4 8 11)
theorem t157684_ok : checkTreeNode 12 85 13 [1,2,12,4,10,7,9,0,8,5,6] [] [] t157684 = true := by
  decide +kernel
def t157683 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157683_ok : checkTreeNode 12 85 13 [1,2,0,4,10,7,9,0,8,5,6] [12] [] t157683 = true := by
  decide +kernel
def t157682 : CertTree := (.conflictDup 3 6 6 8)
theorem t157682_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,12,8,10,5,6] [] [] t157682 = true := by
  decide +kernel
def t157681 : CertTree := (.conflictDup 0 3 8 10)
theorem t157681_ok : checkTreeNode 12 85 13 [1,2,12,4,9,7,0,8,10,5,6] [] [] t157681 = true := by
  decide +kernel
def t157680 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157680_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,0,8,10,5,6] [12] [] t157680 = true := by
  decide +kernel
def t157679 : CertTree := (.branch false t186564 [(2,t186565),(7,t186566)])
theorem t157679_ok : checkTreeNode 12 85 13 [1,2,0,4,8,7,10,0,9,5,6] [] [] t157679 = true := by
  dsimp only [t157679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186564_ok,t186565_ok,t186566_ok]
  decide +kernel
def t117717 : CertTree := (.advance 8 10 t157686)
theorem t117717_ok : checkTreeNode 12 85 12 [1,2,0,4,10,9,8,0,7,5,6] [] [] t117717 = true := by
  dsimp only [t117717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157686_ok]
  decide +kernel
def t117716 : CertTree := (.branch false t157683 [(2,t157684),(7,t157685)])
theorem t117716_ok : checkTreeNode 12 85 12 [1,2,0,4,10,7,9,0,8,5,6] [] [] t117716 = true := by
  dsimp only [t117716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157683_ok,t157684_ok,t157685_ok]
  decide +kernel
def t117715 : CertTree := (.branch false t157680 [(2,t157681),(6,t157682)])
theorem t117715_ok : checkTreeNode 12 85 12 [1,2,0,4,9,7,0,8,10,5,6] [] [] t117715 = true := by
  dsimp only [t117715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157680_ok,t157681_ok,t157682_ok]
  decide +kernel
def t117714 : CertTree := (.advance 3 5 t157679)
theorem t117714_ok : checkTreeNode 12 85 12 [1,2,0,4,8,7,10,0,9,5,6] [] [] t117714 = true := by
  dsimp only [t117714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157679_ok]
  decide +kernel
def t78977 : CertTree := (.conflictDup 6 8 8 11)
theorem t78977_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,10,7,5,6] [] [] t78977 = true := by
  decide +kernel
def t78976 : CertTree := (.advance 9 11 t117717)
theorem t78976_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,8,0,7,5,6] [] [] t78976 = true := by
  dsimp only [t78976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117717_ok]
  decide +kernel
def t78975 : CertTree := (.conflictDup 1 3 8 10)
theorem t78975_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,8,0,7,5,6] [] [] t78975 = true := by
  decide +kernel
def t78974 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t78974_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,0,7,5,6] [10] [] t78974 = true := by
  decide +kernel
def t78973 : CertTree := (.conflictDup 5 7 8 11)
theorem t78973_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,10,9,7,5,6] [] [] t78973 = true := by
  decide +kernel
def t78972 : CertTree := (.conflictDup 4 6 8 11)
theorem t78972_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,0,9,7,5,6] [] [] t78972 = true := by
  decide +kernel
def t78971 : CertTree := (.conflictDup 1 3 8 10)
theorem t78971_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,0,9,7,5,6] [] [] t78971 = true := by
  decide +kernel
def t78970 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78970_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,0,9,7,5,6] [10] [] t78970 = true := by
  decide +kernel
def t78969 : CertTree := (.conflictDup 5 7 7 9)
theorem t78969_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,10,7,5,6] [] [] t78969 = true := by
  decide +kernel
def t78968 : CertTree := (.conflictDup 4 6 8 11)
theorem t78968_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,9,0,7,5,6] [] [] t78968 = true := by
  decide +kernel
def t78967 : CertTree := (.conflictDup 1 3 8 10)
theorem t78967_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,9,0,7,5,6] [] [] t78967 = true := by
  decide +kernel
def t78966 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t78966_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,0,7,5,6] [10] [] t78966 = true := by
  decide +kernel
def t78965 : CertTree := (.conflictDup 4 6 7 9)
theorem t78965_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,10,7,5,6] [] [] t78965 = true := by
  decide +kernel
def t78964 : CertTree := (.conflictDup 5 7 8 11)
theorem t78964_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,10,0,7,5,6] [] [] t78964 = true := by
  decide +kernel
def t78963 : CertTree := (.conflictDup 1 3 8 10)
theorem t78963_ok : checkTreeNode 12 85 11 [1,2,10,4,9,8,0,0,7,5,6] [] [] t78963 = true := by
  decide +kernel
def t78962 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t78962_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,0,7,5,6] [10] [] t78962 = true := by
  decide +kernel
def t78961 : CertTree := (.conflictDup 6 8 8 10)
theorem t78961_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,7,10,5,6] [] [] t78961 = true := by
  decide +kernel
def t78960 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t78960_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,8,7,0,5,6] [] [] t78960 = true := by
  decide +kernel
def t78959 : CertTree := (.conflictDup 0 4 5 7)
theorem t78959_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,8,7,0,5,6] [] [] t78959 = true := by
  decide +kernel
def t78958 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t78958_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,7,0,5,6] [10] [] t78958 = true := by
  decide +kernel
def t78957 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t78957_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,10,7,9,5,6] [] [] t78957 = true := by
  decide +kernel
def t78956 : CertTree := (.conflictDup 3 5 8 10)
theorem t78956_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,0,7,9,5,6] [] [] t78956 = true := by
  decide +kernel
def t78955 : CertTree := (.conflictDup 2 4 8 10)
theorem t78955_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,0,7,9,5,6] [] [] t78955 = true := by
  decide +kernel
def t78954 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78954_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,0,7,9,5,6] [10] [] t78954 = true := by
  decide +kernel
def t78953 : CertTree := (.conflictDup 5 7 7 9)
theorem t78953_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,7,10,5,6] [] [] t78953 = true := by
  decide +kernel
def t78952 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t78952_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,9,7,0,5,6] [] [] t78952 = true := by
  decide +kernel
def t78951 : CertTree := (.conflictDup 1 4 6 8)
theorem t78951_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,9,7,0,5,6] [] [] t78951 = true := by
  decide +kernel
def t78950 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t78950_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,7,0,5,6] [10] [] t78950 = true := by
  decide +kernel
def t78949 : CertTree := (.conflictDup 3 6 8 11)
theorem t78949_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,7,10,5,6] [] [] t78949 = true := by
  decide +kernel
def t78948 : CertTree := (.conflictDup 4 6 6 8)
theorem t78948_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,10,7,0,5,6] [] [] t78948 = true := by
  decide +kernel
def t78947 : CertTree := (.conflictDup 0 4 4 6)
theorem t78947_ok : checkTreeNode 12 85 11 [1,2,10,4,9,8,0,7,0,5,6] [] [] t78947 = true := by
  decide +kernel
def t78946 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t78946_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,7,0,5,6] [10] [] t78946 = true := by
  decide +kernel
def t78945 : CertTree := (.conflictDup 3 6 8 11)
theorem t78945_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,0,7,10,5,6] [] [] t78945 = true := by
  decide +kernel
def t78944 : CertTree := (.conflictDup 4 6 6 8)
theorem t78944_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,10,7,0,5,6] [] [] t78944 = true := by
  decide +kernel
def t78943 : CertTree := (.conflictDup 0 4 4 6)
theorem t78943_ok : checkTreeNode 12 85 11 [1,2,10,4,8,9,0,7,0,5,6] [] [] t78943 = true := by
  decide +kernel
def t78942 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t78942_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,0,7,0,5,6] [10] [] t78942 = true := by
  decide +kernel
def t78941 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t78941_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,10,8,5,6] [] [] t78941 = true := by
  decide +kernel
def t78940 : CertTree := (.conflictDup 4 6 8 11)
theorem t78940_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,7,0,8,5,6] [] [] t78940 = true := by
  decide +kernel
def t78939 : CertTree := (.conflictDup 0 3 8 10)
theorem t78939_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,7,0,8,5,6] [] [] t78939 = true := by
  decide +kernel
def t78938 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t78938_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,0,8,5,6] [10] [] t78938 = true := by
  decide +kernel
def t78937 : CertTree := (.conflictDup 6 8 8 10)
theorem t78937_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,8,10,5,6] [] [] t78937 = true := by
  decide +kernel
def t78936 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t78936_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,7,8,0,5,6] [] [] t78936 = true := by
  decide +kernel
def t78935 : CertTree := (.conflictDup 1 4 5 7)
theorem t78935_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,7,8,0,5,6] [] [] t78935 = true := by
  decide +kernel
def t78934 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t78934_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,8,0,5,6] [10] [] t78934 = true := by
  decide +kernel
def t78933 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t78933_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,7,10,9,5,6] [] [] t78933 = true := by
  decide +kernel
def t78932 : CertTree := (.conflictDup 3 5 8 10)
theorem t78932_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,7,0,9,5,6] [] [] t78932 = true := by
  decide +kernel
def t78931 : CertTree := (.conflictDup 2 4 8 10)
theorem t78931_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,7,0,9,5,6] [] [] t78931 = true := by
  decide +kernel
def t78930 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t78930_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,7,0,9,5,6] [10] [] t78930 = true := by
  decide +kernel
def t78929 : CertTree := (.conflictDup 5 7 8 10)
theorem t78929_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,7,9,10,5,6] [] [] t78929 = true := by
  decide +kernel
def t78928 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t78928_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,7,9,0,5,6] [] [] t78928 = true := by
  decide +kernel
def t78927 : CertTree := (.conflictDup 1 4 6 8)
theorem t78927_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,7,9,0,5,6] [] [] t78927 = true := by
  decide +kernel
def t78926 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t78926_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,7,9,0,5,6] [10] [] t78926 = true := by
  decide +kernel
def t78925 : CertTree := (.conflictDup 3 6 8 11)
theorem t78925_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,7,0,10,5,6] [] [] t78925 = true := by
  decide +kernel
def t78924 : CertTree := (.conflictDup 4 6 6 8)
theorem t78924_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,7,10,0,5,6] [] [] t78924 = true := by
  decide +kernel
def t78923 : CertTree := (.conflictDup 0 4 4 6)
theorem t78923_ok : checkTreeNode 12 85 11 [1,2,10,4,9,8,7,0,0,5,6] [] [] t78923 = true := by
  decide +kernel
def t78922 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t78922_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,7,0,0,5,6] [10] [] t78922 = true := by
  decide +kernel
def t78921 : CertTree := (.conflictDup 3 6 8 11)
theorem t78921_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,7,0,10,5,6] [] [] t78921 = true := by
  decide +kernel
def t78920 : CertTree := (.conflictDup 4 6 6 8)
theorem t78920_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,7,10,0,5,6] [] [] t78920 = true := by
  decide +kernel
def t78919 : CertTree := (.conflictDup 1 4 5 7)
theorem t78919_ok : checkTreeNode 12 85 11 [1,2,10,4,8,9,7,0,0,5,6] [] [] t78919 = true := by
  decide +kernel
def t78918 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t78918_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,7,0,0,5,6] [10] [] t78918 = true := by
  decide +kernel
def t78917 : CertTree := (.conflictDup 6 8 8 11)
theorem t78917_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,10,9,8,5,6] [] [] t78917 = true := by
  decide +kernel
def t78916 : CertTree := (.conflictDup 4 6 7 9)
theorem t78916_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,0,9,8,5,6] [] [] t78916 = true := by
  decide +kernel
def t78915 : CertTree := (.conflictDup 0 3 8 10)
theorem t78915_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,0,9,8,5,6] [] [] t78915 = true := by
  decide +kernel
def t78914 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78914_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,0,9,8,5,6] [10] [] t78914 = true := by
  decide +kernel
def t78913 : CertTree := (.conflictDup 6 8 8 11)
theorem t78913_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,10,8,5,6] [] [] t78913 = true := by
  decide +kernel
def t78912 : CertTree := (.advance 9 11 t117716)
theorem t78912_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,9,0,8,5,6] [] [] t78912 = true := by
  dsimp only [t78912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117716_ok]
  decide +kernel
def t78911 : CertTree := (.conflictDup 0 3 8 10)
theorem t78911_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,9,0,8,5,6] [] [] t78911 = true := by
  decide +kernel
def t78910 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t78910_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,0,8,5,6] [10] [] t78910 = true := by
  decide +kernel
def t78909 : CertTree := (.conflictDup 5 7 7 9)
theorem t78909_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,10,8,9,5,6] [] [] t78909 = true := by
  decide +kernel
def t78908 : CertTree := (.conflictDup 3 5 8 10)
theorem t78908_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,0,8,9,5,6] [] [] t78908 = true := by
  decide +kernel
def t78907 : CertTree := (.conflictDup 2 4 8 10)
theorem t78907_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,0,8,9,5,6] [] [] t78907 = true := by
  decide +kernel
def t78906 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78906_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,0,8,9,5,6] [10] [] t78906 = true := by
  decide +kernel
def t78905 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t78905_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,8,10,5,6] [] [] t78905 = true := by
  decide +kernel
def t78904 : CertTree := (.conflictDup 4 6 6 8)
theorem t78904_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,9,8,0,5,6] [] [] t78904 = true := by
  decide +kernel
def t78903 : CertTree := (.conflictDup 0 4 6 8)
theorem t78903_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,9,8,0,5,6] [] [] t78903 = true := by
  decide +kernel
def t78902 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t78902_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,8,0,5,6] [10] [] t78902 = true := by
  decide +kernel
def t78901 : CertTree := (.advance 9 11 t117715)
theorem t78901_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,0,8,10,5,6] [] [] t78901 = true := by
  dsimp only [t78901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117715_ok]
  decide +kernel
def t78900 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t78900_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,10,8,0,5,6] [] [] t78900 = true := by
  decide +kernel
def t78899 : CertTree := (.conflictDup 1 4 4 6)
theorem t78899_ok : checkTreeNode 12 85 11 [1,2,10,4,9,7,0,8,0,5,6] [] [] t78899 = true := by
  decide +kernel
def t78898 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t78898_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,0,8,0,5,6] [10] [] t78898 = true := by
  decide +kernel
def t78897 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t78897_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,8,10,9,5,6] [] [] t78897 = true := by
  decide +kernel
def t78896 : CertTree := (.conflictDup 3 5 8 10)
theorem t78896_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,8,0,9,5,6] [] [] t78896 = true := by
  decide +kernel
def t78895 : CertTree := (.conflictDup 2 4 8 10)
theorem t78895_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,8,0,9,5,6] [] [] t78895 = true := by
  decide +kernel
def t78894 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t78894_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,8,0,9,5,6] [10] [] t78894 = true := by
  decide +kernel
def t78893 : CertTree := (.conflictDup 5 7 8 10)
theorem t78893_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,8,9,10,5,6] [] [] t78893 = true := by
  decide +kernel
def t78892 : CertTree := (.conflictDup 4 6 6 8)
theorem t78892_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,8,9,0,5,6] [] [] t78892 = true := by
  decide +kernel
def t78891 : CertTree := (.conflictDup 0 4 6 8)
theorem t78891_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,8,9,0,5,6] [] [] t78891 = true := by
  decide +kernel
def t78890 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t78890_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,8,9,0,5,6] [10] [] t78890 = true := by
  decide +kernel
def t78889 : CertTree := (.conflictDup 5 7 8 10)
theorem t78889_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,8,0,10,5,6] [] [] t78889 = true := by
  decide +kernel
def t78888 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t78888_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,8,10,0,5,6] [] [] t78888 = true := by
  decide +kernel
def t78887 : CertTree := (.conflictDup 1 4 4 6)
theorem t78887_ok : checkTreeNode 12 85 11 [1,2,10,4,9,7,8,0,0,5,6] [] [] t78887 = true := by
  decide +kernel
def t78886 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t78886_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,8,0,0,5,6] [10] [] t78886 = true := by
  decide +kernel
def t78885 : CertTree := (.conflictDup 3 6 7 9)
theorem t78885_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,0,10,9,5,6] [] [] t78885 = true := by
  decide +kernel
def t78884 : CertTree := (.advance 9 11 t117714)
theorem t78884_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,10,0,9,5,6] [] [] t78884 = true := by
  dsimp only [t78884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117714_ok]
  decide +kernel
def t78883 : CertTree := (.conflictDup 2 4 8 10)
theorem t78883_ok : checkTreeNode 12 85 11 [1,2,10,4,8,7,0,0,9,5,6] [] [] t78883 = true := by
  decide +kernel
def t78882 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t78882_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,0,0,9,5,6] [10] [] t78882 = true := by
  decide +kernel
def t78881 : CertTree := (.conflictDup 4 6 8 10)
theorem t78881_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,0,9,10,5,6] [] [] t78881 = true := by
  decide +kernel
def t78880 : CertTree := (.conflictDup 3 6 6 8)
theorem t78880_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,10,9,0,5,6] [] [] t78880 = true := by
  decide +kernel
def t78879 : CertTree := (.conflictDup 1 3 3 5)
theorem t78879_ok : checkTreeNode 12 85 11 [1,2,10,4,8,7,0,9,0,5,6] [] [] t78879 = true := by
  decide +kernel
def t78878 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t78878_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,0,9,0,5,6] [10] [] t78878 = true := by
  decide +kernel
def t78877 : CertTree := (.conflictDup 4 6 8 10)
theorem t78877_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,9,0,10,5,6] [] [] t78877 = true := by
  decide +kernel
def t78876 : CertTree := (.conflictDup 3 6 6 8)
theorem t78876_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,9,10,0,5,6] [] [] t78876 = true := by
  decide +kernel
def t78875 : CertTree := (.conflictDup 1 4 5 7)
theorem t78875_ok : checkTreeNode 12 85 11 [1,2,10,4,8,7,9,0,0,5,6] [] [] t78875 = true := by
  decide +kernel
def t78874 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t78874_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,9,0,0,5,6] [10] [] t78874 = true := by
  decide +kernel
def t43063 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t43063_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,9,7,5,6] [] [] t43063 = true := by
  decide +kernel
def t43062 : CertTree := (.branch false t78974 [(2,t78975),(4,t78976),(7,t78977)])
theorem t43062_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,8,0,7,5,6] [] [] t43062 = true := by
  dsimp only [t43062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78974_ok,t78975_ok,t78976_ok,t78977_ok]
  decide +kernel
def t43061 : CertTree := (.dual 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c)] [])
theorem t43061_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,8,0,7,5,6] [] [] t43061 = true := by
  decide +kernel
def t43060 : CertTree := (.conflictDup 1 3 9 11)
theorem t43060_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,8,0,7,5,6] [] [] t43060 = true := by
  decide +kernel
def t43059 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43059_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,0,7,5,6] [9] [] t43059 = true := by
  decide +kernel
def t43058 : CertTree := (.branch false t78970 [(2,t78971),(4,t78972),(6,t78973)])
theorem t43058_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,9,7,5,6] [] [] t43058 = true := by
  dsimp only [t43058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78970_ok,t78971_ok,t78972_ok,t78973_ok]
  decide +kernel
def t43057 : CertTree := (.branch false t78966 [(2,t78967),(4,t78968),(7,t78969)])
theorem t43057_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,9,0,7,5,6] [] [] t43057 = true := by
  dsimp only [t43057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78966_ok,t78967_ok,t78968_ok,t78969_ok]
  decide +kernel
def t43056 : CertTree := (.branch false t78962 [(2,t78963),(6,t78964),(7,t78965)])
theorem t43056_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,0,0,7,5,6] [] [] t43056 = true := by
  dsimp only [t43056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78962_ok,t78963_ok,t78964_ok,t78965_ok]
  decide +kernel
def t43055 : CertTree := (.conflictDup 1 3 9 11)
theorem t43055_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,0,0,7,5,6] [] [] t43055 = true := by
  decide +kernel
def t43054 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43054_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,0,7,5,6] [9] [] t43054 = true := by
  decide +kernel
def t43053 : CertTree := (.dual 10004 [(455,p 0x9a2414834518828c2),(909,p 0x89a314824418820c2),(454,p 0x6962948)] [])
theorem t43053_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,7,9,5,6] [] [] t43053 = true := by
  decide +kernel
def t43052 : CertTree := (.branch false t78958 [(2,t78959),(4,t78960),(8,t78961)])
theorem t43052_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,8,7,0,5,6] [] [] t43052 = true := by
  dsimp only [t43052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78958_ok,t78959_ok,t78960_ok,t78961_ok]
  decide +kernel
def t43051 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t43051_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,8,7,0,5,6] [] [] t43051 = true := by
  decide +kernel
def t43050 : CertTree := (.conflictDup 1 3 9 11)
theorem t43050_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,8,7,0,5,6] [] [] t43050 = true := by
  decide +kernel
def t43049 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43049_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,7,0,5,6] [9] [] t43049 = true := by
  decide +kernel
def t43048 : CertTree := (.branch false t78954 [(2,t78955),(4,t78956),(6,t78957)])
theorem t43048_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,7,9,5,6] [] [] t43048 = true := by
  dsimp only [t43048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78954_ok,t78955_ok,t78956_ok,t78957_ok]
  decide +kernel
def t43047 : CertTree := (.branch false t78950 [(2,t78951),(4,t78952),(8,t78953)])
theorem t43047_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,9,7,0,5,6] [] [] t43047 = true := by
  dsimp only [t43047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78950_ok,t78951_ok,t78952_ok,t78953_ok]
  decide +kernel
def t43046 : CertTree := (.branch false t78946 [(2,t78947),(6,t78948),(8,t78949)])
theorem t43046_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,0,7,0,5,6] [] [] t43046 = true := by
  dsimp only [t43046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78946_ok,t78947_ok,t78948_ok,t78949_ok]
  decide +kernel
def t43045 : CertTree := (.conflictDup 1 3 9 11)
theorem t43045_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,0,7,0,5,6] [] [] t43045 = true := by
  decide +kernel
def t43044 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43044_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,7,0,5,6] [9] [] t43044 = true := by
  decide +kernel
def t43043 : CertTree := (.dual 9 [(1,p 0x1544731439882c518828c2),(1,p 0x1e318c)] [])
theorem t43043_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,0,7,9,5,6] [] [] t43043 = true := by
  decide +kernel
def t43042 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t43042_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,9,7,0,5,6] [] [] t43042 = true := by
  decide +kernel
def t43041 : CertTree := (.branch false t78942 [(2,t78943),(6,t78944),(8,t78945)])
theorem t43041_ok : checkTreeNode 12 85 10 [1,2,0,4,8,9,0,7,0,5,6] [] [] t43041 = true := by
  dsimp only [t43041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78942_ok,t78943_ok,t78944_ok,t78945_ok]
  decide +kernel
def t43040 : CertTree := (.conflictDup 1 3 9 11)
theorem t43040_ok : checkTreeNode 12 85 10 [1,2,9,4,8,0,0,7,0,5,6] [] [] t43040 = true := by
  decide +kernel
def t43039 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t43039_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,0,7,0,5,6] [9] [] t43039 = true := by
  decide +kernel
def t43038 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t43038_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,9,8,5,6] [] [] t43038 = true := by
  decide +kernel
def t43037 : CertTree := (.branch false t78938 [(2,t78939),(4,t78940),(7,t78941)])
theorem t43037_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,7,0,8,5,6] [] [] t43037 = true := by
  dsimp only [t43037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78938_ok,t78939_ok,t78940_ok,t78941_ok]
  decide +kernel
def t43036 : CertTree := (.conflictDup 3 5 8 10)
theorem t43036_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,7,0,8,5,6] [] [] t43036 = true := by
  decide +kernel
def t43035 : CertTree := (.conflictDup 1 3 9 11)
theorem t43035_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,7,0,8,5,6] [] [] t43035 = true := by
  decide +kernel
def t43034 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43034_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,0,8,5,6] [9] [] t43034 = true := by
  decide +kernel
def t43033 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t43033_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,8,9,5,6] [] [] t43033 = true := by
  decide +kernel
def t43032 : CertTree := (.branch false t78934 [(2,t78935),(4,t78936),(8,t78937)])
theorem t43032_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,7,8,0,5,6] [] [] t43032 = true := by
  dsimp only [t43032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78934_ok,t78935_ok,t78936_ok,t78937_ok]
  decide +kernel
def t43031 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t43031_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,7,8,0,5,6] [] [] t43031 = true := by
  decide +kernel
def t43030 : CertTree := (.conflictDup 1 3 9 11)
theorem t43030_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,7,8,0,5,6] [] [] t43030 = true := by
  decide +kernel
def t43029 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43029_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,8,0,5,6] [9] [] t43029 = true := by
  decide +kernel
def t43028 : CertTree := (.branch false t78930 [(2,t78931),(4,t78932),(7,t78933)])
theorem t43028_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,0,9,5,6] [] [] t43028 = true := by
  dsimp only [t43028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78930_ok,t78931_ok,t78932_ok,t78933_ok]
  decide +kernel
def t43027 : CertTree := (.branch false t78926 [(2,t78927),(4,t78928),(8,t78929)])
theorem t43027_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,9,0,5,6] [] [] t43027 = true := by
  dsimp only [t43027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78926_ok,t78927_ok,t78928_ok,t78929_ok]
  decide +kernel
def t43026 : CertTree := (.branch false t78922 [(2,t78923),(7,t78924),(8,t78925)])
theorem t43026_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,7,0,0,5,6] [] [] t43026 = true := by
  dsimp only [t43026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78922_ok,t78923_ok,t78924_ok,t78925_ok]
  decide +kernel
def t43025 : CertTree := (.conflictDup 1 3 9 11)
theorem t43025_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,7,0,0,5,6] [] [] t43025 = true := by
  decide +kernel
def t43024 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43024_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,0,0,5,6] [9] [] t43024 = true := by
  decide +kernel
def t43023 : CertTree := (.dual 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c)] [])
theorem t43023_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,7,0,9,5,6] [] [] t43023 = true := by
  decide +kernel
def t43022 : CertTree := (.dual 10000 [(1111,p 0x5cb4a0524e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t43022_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,7,9,0,5,6] [] [] t43022 = true := by
  decide +kernel
def t43021 : CertTree := (.branch false t78918 [(2,t78919),(7,t78920),(8,t78921)])
theorem t43021_ok : checkTreeNode 12 85 10 [1,2,0,4,8,9,7,0,0,5,6] [] [] t43021 = true := by
  dsimp only [t43021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78918_ok,t78919_ok,t78920_ok,t78921_ok]
  decide +kernel
def t43020 : CertTree := (.conflictDup 1 3 9 11)
theorem t43020_ok : checkTreeNode 12 85 10 [1,2,9,4,8,0,7,0,0,5,6] [] [] t43020 = true := by
  decide +kernel
def t43019 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t43019_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,7,0,0,5,6] [9] [] t43019 = true := by
  decide +kernel
def t43018 : CertTree := (.branch false t78914 [(2,t78915),(4,t78916),(6,t78917)])
theorem t43018_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,9,8,5,6] [] [] t43018 = true := by
  dsimp only [t43018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78914_ok,t78915_ok,t78916_ok,t78917_ok]
  decide +kernel
def t43017 : CertTree := (.branch false t78910 [(2,t78911),(4,t78912),(7,t78913)])
theorem t43017_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,0,8,5,6] [] [] t43017 = true := by
  dsimp only [t43017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78910_ok,t78911_ok,t78912_ok,t78913_ok]
  decide +kernel
def t43016 : CertTree := (.conflictDup 3 5 8 10)
theorem t43016_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,0,8,5,6] [] [] t43016 = true := by
  decide +kernel
def t43015 : CertTree := (.conflictDup 1 3 9 11)
theorem t43015_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,0,8,5,6] [] [] t43015 = true := by
  decide +kernel
def t43014 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43014_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,0,8,5,6] [9] [] t43014 = true := by
  decide +kernel
def t43013 : CertTree := (.branch false t78906 [(2,t78907),(4,t78908),(6,t78909)])
theorem t43013_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,8,9,5,6] [] [] t43013 = true := by
  dsimp only [t43013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78906_ok,t78907_ok,t78908_ok,t78909_ok]
  decide +kernel
def t43012 : CertTree := (.branch false t78902 [(2,t78903),(4,t78904),(8,t78905)])
theorem t43012_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,8,0,5,6] [] [] t43012 = true := by
  dsimp only [t43012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78902_ok,t78903_ok,t78904_ok,t78905_ok]
  decide +kernel
def t43011 : CertTree := (.branch false t78898 [(2,t78899),(6,t78900),(8,t78901)])
theorem t43011_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,8,0,5,6] [] [] t43011 = true := by
  dsimp only [t43011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78898_ok,t78899_ok,t78900_ok,t78901_ok]
  decide +kernel
def t43010 : CertTree := (.conflictDup 1 3 9 11)
theorem t43010_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,8,0,5,6] [] [] t43010 = true := by
  decide +kernel
def t43009 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43009_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,8,0,5,6] [9] [] t43009 = true := by
  decide +kernel
def t43008 : CertTree := (.branch false t78894 [(2,t78895),(4,t78896),(7,t78897)])
theorem t43008_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,0,9,5,6] [] [] t43008 = true := by
  dsimp only [t43008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78894_ok,t78895_ok,t78896_ok,t78897_ok]
  decide +kernel
def t43007 : CertTree := (.branch false t78890 [(2,t78891),(4,t78892),(8,t78893)])
theorem t43007_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,9,0,5,6] [] [] t43007 = true := by
  dsimp only [t43007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78890_ok,t78891_ok,t78892_ok,t78893_ok]
  decide +kernel
def t43006 : CertTree := (.branch false t78886 [(2,t78887),(7,t78888),(8,t78889)])
theorem t43006_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,8,0,0,5,6] [] [] t43006 = true := by
  dsimp only [t43006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78886_ok,t78887_ok,t78888_ok,t78889_ok]
  decide +kernel
def t43005 : CertTree := (.conflictDup 1 3 9 11)
theorem t43005_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,8,0,0,5,6] [] [] t43005 = true := by
  decide +kernel
def t43004 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43004_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,0,0,5,6] [9] [] t43004 = true := by
  decide +kernel
def t43003 : CertTree := (.branch false t78882 [(2,t78883),(6,t78884),(7,t78885)])
theorem t43003_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,0,9,5,6] [] [] t43003 = true := by
  dsimp only [t43003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78882_ok,t78883_ok,t78884_ok,t78885_ok]
  decide +kernel
def t43002 : CertTree := (.branch false t78878 [(2,t78879),(6,t78880),(8,t78881)])
theorem t43002_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,9,0,5,6] [] [] t43002 = true := by
  dsimp only [t43002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78878_ok,t78879_ok,t78880_ok,t78881_ok]
  decide +kernel
def t43001 : CertTree := (.branch false t78874 [(2,t78875),(7,t78876),(8,t78877)])
theorem t43001_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,9,0,0,5,6] [] [] t43001 = true := by
  dsimp only [t43001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78874_ok,t78875_ok,t78876_ok,t78877_ok]
  decide +kernel
def t43000 : CertTree := (.conflictDup 1 3 9 11)
theorem t43000_ok : checkTreeNode 12 85 10 [1,2,9,4,8,7,0,0,0,5,6] [] [] t43000 = true := by
  decide +kernel
def t42999 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t42999_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,0,0,5,6] [9] [] t42999 = true := by
  decide +kernel
def t42998 : CertTree := (.dual 42 [(2,p 0x1728e622414834618830c2),(2,p 0x1320e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] [])
theorem t42998_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,9,8,5,7] [] [] t42998 = true := by
  decide +kernel
def t42997 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t42997_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,9,0,8,5,7] [] [] t42997 = true := by
  decide +kernel
def t42996 : CertTree := (.conflictDup 3 5 8 10)
theorem t42996_ok : checkTreeNode 12 85 10 [1,2,0,4,9,6,0,0,8,5,7] [] [] t42996 = true := by
  decide +kernel
def t42995 : CertTree := (.conflictDup 0 3 9 11)
theorem t42995_ok : checkTreeNode 12 85 10 [1,2,9,4,0,6,0,0,8,5,7] [] [] t42995 = true := by
  decide +kernel
def t42994 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42994_ok : checkTreeNode 12 85 10 [1,2,0,4,0,6,0,0,8,5,7] [9] [] t42994 = true := by
  decide +kernel
def t21656 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t21656_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,8,7,5,6] [] [] t21656 = true := by
  decide +kernel
def t21655 : CertTree := (.branch false t43059 [(2,t43060),(4,t43061),(5,t43062),(7,t43063)])
theorem t21655_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,8,0,7,5,6] [] [] t21655 = true := by
  dsimp only [t21655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43059_ok,t43060_ok,t43061_ok,t43062_ok,t43063_ok]
  decide +kernel
def t21654 : CertTree := (.branch false t43054 [(2,t43055),(4,t43056),(6,t43057),(7,t43058)])
theorem t21654_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,0,0,7,5,6] [] [] t21654 = true := by
  dsimp only [t21654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43054_ok,t43055_ok,t43056_ok,t43057_ok,t43058_ok]
  decide +kernel
def t21653 : CertTree := (.conflictDup 3 5 8 10)
theorem t21653_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,0,0,7,5,6] [] [] t21653 = true := by
  decide +kernel
def t21652 : CertTree := (.conflictDup 0 3 9 11)
theorem t21652_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,0,0,7,5,6] [] [] t21652 = true := by
  decide +kernel
def t21651 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t21651_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,0,7,5,6] [8] [] t21651 = true := by
  decide +kernel
def t21650 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t21650_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,7,8,5,6] [] [] t21650 = true := by
  decide +kernel
def t21649 : CertTree := (.branch false t43049 [(2,t43050),(4,t43051),(5,t43052),(8,t43053)])
theorem t21649_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,8,7,0,5,6] [] [] t21649 = true := by
  dsimp only [t21649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43049_ok,t43050_ok,t43051_ok,t43052_ok,t43053_ok]
  decide +kernel
def t21648 : CertTree := (.branch false t43044 [(2,t43045),(4,t43046),(6,t43047),(8,t43048)])
theorem t21648_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,0,7,0,5,6] [] [] t21648 = true := by
  dsimp only [t21648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43044_ok,t43045_ok,t43046_ok,t43047_ok,t43048_ok]
  decide +kernel
def t21647 : CertTree := (.branch false t43039 [(2,t43040),(5,t43041),(6,t43042),(8,t43043)])
theorem t21647_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,0,7,0,5,6] [] [] t21647 = true := by
  dsimp only [t21647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43039_ok,t43040_ok,t43041_ok,t43042_ok,t43043_ok]
  decide +kernel
def t21646 : CertTree := (.conflictDup 0 3 9 11)
theorem t21646_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,0,7,0,5,6] [] [] t21646 = true := by
  decide +kernel
def t21645 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t21645_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,7,0,5,6] [8] [] t21645 = true := by
  decide +kernel
def t21644 : CertTree := (.branch false t43034 [(2,t43035),(4,t43036),(5,t43037),(7,t43038)])
theorem t21644_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,0,8,5,6] [] [] t21644 = true := by
  dsimp only [t21644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43034_ok,t43035_ok,t43036_ok,t43037_ok,t43038_ok]
  decide +kernel
def t21643 : CertTree := (.branch false t43029 [(2,t43030),(4,t43031),(5,t43032),(8,t43033)])
theorem t21643_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,8,0,5,6] [] [] t21643 = true := by
  dsimp only [t21643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43029_ok,t43030_ok,t43031_ok,t43032_ok,t43033_ok]
  decide +kernel
def t21642 : CertTree := (.branch false t43024 [(2,t43025),(4,t43026),(7,t43027),(8,t43028)])
theorem t21642_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,7,0,0,5,6] [] [] t21642 = true := by
  dsimp only [t21642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43024_ok,t43025_ok,t43026_ok,t43027_ok,t43028_ok]
  decide +kernel
def t21641 : CertTree := (.branch false t43019 [(2,t43020),(5,t43021),(7,t43022),(8,t43023)])
theorem t21641_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,7,0,0,5,6] [] [] t21641 = true := by
  dsimp only [t21641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43019_ok,t43020_ok,t43021_ok,t43022_ok,t43023_ok]
  decide +kernel
def t21640 : CertTree := (.conflictDup 0 3 9 11)
theorem t21640_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,7,0,0,5,6] [] [] t21640 = true := by
  decide +kernel
def t21639 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t21639_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,0,0,5,6] [8] [] t21639 = true := by
  decide +kernel
def t21638 : CertTree := (.branch false t43014 [(2,t43015),(4,t43016),(6,t43017),(7,t43018)])
theorem t21638_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,0,8,5,6] [] [] t21638 = true := by
  dsimp only [t21638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43014_ok,t43015_ok,t43016_ok,t43017_ok,t43018_ok]
  decide +kernel
def t21637 : CertTree := (.branch false t43009 [(2,t43010),(4,t43011),(6,t43012),(8,t43013)])
theorem t21637_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,8,0,5,6] [] [] t21637 = true := by
  dsimp only [t21637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43009_ok,t43010_ok,t43011_ok,t43012_ok,t43013_ok]
  decide +kernel
def t21636 : CertTree := (.branch false t43004 [(2,t43005),(4,t43006),(7,t43007),(8,t43008)])
theorem t21636_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,8,0,0,5,6] [] [] t21636 = true := by
  dsimp only [t21636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43004_ok,t43005_ok,t43006_ok,t43007_ok,t43008_ok]
  decide +kernel
def t21635 : CertTree := (.branch false t42999 [(2,t43000),(6,t43001),(7,t43002),(8,t43003)])
theorem t21635_ok : checkTreeNode 12 85 9 [1,2,0,4,8,7,0,0,0,5,6] [] [] t21635 = true := by
  dsimp only [t21635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42999_ok,t43000_ok,t43001_ok,t43002_ok,t43003_ok]
  decide +kernel
def t21634 : CertTree := (.conflictDup 0 3 9 11)
theorem t21634_ok : checkTreeNode 12 85 9 [1,2,8,4,0,7,0,0,0,5,6] [] [] t21634 = true := by
  decide +kernel
def t21633 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t21633_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,0,0,5,6] [8] [] t21633 = true := by
  decide +kernel
def t21632 : CertTree := (.branch false t42994 [(2,t42995),(4,t42996),(6,t42997),(7,t42998)])
theorem t21632_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,0,8,5,7] [] [] t21632 = true := by
  dsimp only [t21632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42994_ok,t42995_ok,t42996_ok,t42997_ok,t42998_ok]
  decide +kernel
def t21631 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t21631_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,8,0,5,7] [] [] t21631 = true := by
  decide +kernel
def t21630 : CertTree := (.dual 9997 [(370,p 0xbae520e25061e39482c418820c2),(741,p 0xbaa4a0e21061e39482c418820c2),(370,p 0xbaa4a0e21061e394824418820c2)] [])
theorem t21630_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,8,0,0,5,7] [] [] t21630 = true := by
  decide +kernel
def t21629 : CertTree := (.conflictDup 3 5 9 11)
theorem t21629_ok : checkTreeNode 12 85 9 [1,2,0,4,8,6,0,0,0,5,7] [] [] t21629 = true := by
  decide +kernel
def t21628 : CertTree := (.conflictDup 2 4 9 11)
theorem t21628_ok : checkTreeNode 12 85 9 [1,2,8,4,0,6,0,0,0,5,7] [] [] t21628 = true := by
  decide +kernel
def t21627 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t21627_ok : checkTreeNode 12 85 9 [1,2,0,4,0,6,0,0,0,5,7] [8] [] t21627 = true := by
  decide +kernel
def t10468 : CertTree := (.branch false t21651 [(2,t21652),(4,t21653),(5,t21654),(6,t21655),(7,t21656)])
theorem t10468_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,0,7,5,6] [] [] t10468 = true := by
  dsimp only [t10468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21651_ok,t21652_ok,t21653_ok,t21654_ok,t21655_ok,t21656_ok]
  decide +kernel
def t10467 : CertTree := (.branch false t21645 [(2,t21646),(4,t21647),(5,t21648),(6,t21649),(8,t21650)])
theorem t10467_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,7,0,5,6] [] [] t10467 = true := by
  dsimp only [t10467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21645_ok,t21646_ok,t21647_ok,t21648_ok,t21649_ok,t21650_ok]
  decide +kernel
def t10466 : CertTree := (.branch false t21639 [(2,t21640),(4,t21641),(5,t21642),(7,t21643),(8,t21644)])
theorem t10466_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,7,0,0,5,6] [] [] t10466 = true := by
  dsimp only [t10466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21639_ok,t21640_ok,t21641_ok,t21642_ok,t21643_ok,t21644_ok]
  decide +kernel
def t10465 : CertTree := (.branch false t21633 [(2,t21634),(4,t21635),(6,t21636),(7,t21637),(8,t21638)])
theorem t10465_ok : checkTreeNode 12 85 8 [1,2,0,4,0,7,0,0,0,5,6] [] [] t10465 = true := by
  dsimp only [t10465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21633_ok,t21634_ok,t21635_ok,t21636_ok,t21637_ok,t21638_ok]
  decide +kernel
def t10464 : CertTree := (.conflictDup 3 5 9 11)
theorem t10464_ok : checkTreeNode 12 85 8 [1,2,0,4,7,0,0,0,0,5,6] [] [] t10464 = true := by
  decide +kernel
def t10463 : CertTree := (.conflictDup 2 4 9 11)
theorem t10463_ok : checkTreeNode 12 85 8 [1,2,7,4,0,0,0,0,0,5,6] [] [] t10463 = true := by
  decide +kernel
def t10462 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t10462_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,0,0,5,6] [7] [] t10462 = true := by
  decide +kernel
def t10461 : CertTree := (.branch false t21627 [(2,t21628),(4,t21629),(6,t21630),(7,t21631),(8,t21632)])
theorem t10461_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,0,0,5,7] [] [] t10461 = true := by
  dsimp only [t10461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21627_ok,t21628_ok,t21629_ok,t21630_ok,t21631_ok,t21632_ok]
  decide +kernel
def t10460 : CertTree := (.dual 10004 [(146,p 0x5cb5a85ad25d72ce62241483c718830c2),(631,p 0x5cb5a85ad25d520e61e39482c518820c2),(485,p 0x5cb5a85ad25d120e61e314824418820c2),(49,p 0xb96b50f1ce6162948),(48,p 0x2e5ad41ce7162948),(49,p 0x5cb5a839ce),(4369,p 0x5ad6)] [])
theorem t10460_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,0,7,5,0] [] [] t10460 = true := by
  decide +kernel
def t10459 : CertTree := (.dual 10004 [(146,p 0x5cb5a8b9694172ce62241483c718830c2),(631,p 0x5cb5a8b96941520e61e39482c518820c2),(485,p 0x5cb5a8b96941120e61e314824418820c2),(49,p 0x172d6a14948f1ce6162948),(48,p 0x5cb5a852521ce7162948),(49,p 0xb96b50a4a439ce),(4369,p 0x5ad6)] [])
theorem t10459_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,7,0,5,0] [] [] t10459 = true := by
  decide +kernel
def t10458 : CertTree := (.dual 10003 [(146,p 0x5cb5a8bae5a0e2d062241483c718830c2),(631,p 0x5cb5a8bae520e21061e39482c518820c2),(485,p 0x5cb5a8bae420e21061e314824418820c2),(97,p 0x2e5ad42929162948),(49,p 0x5cb5a85252),(4369,p 0x5ad6)] [])
theorem t10458_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,7,0,0,5,0] [] [] t10458 = true := by
  decide +kernel
def t10457 : CertTree := (.dual 10004 [(146,p 0x5cb5a8baeb96730839441c83c718830c2),(631,p 0x5cb5a8baea90730739439c82c518820c2),(485,p 0x2e5ad45d744839839ca24418820c2),(49,p 0x2e5ad429291e39cc),(97,p 0xb96b50a4a439ce),(4369,p 0x5ad6)] [])
theorem t10457_ok : checkTreeNode 12 85 8 [1,2,0,4,7,6,0,0,0,5,0] [] [] t10457 = true := by
  decide +kernel
def t10456 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t10456_ok : checkTreeNode 12 85 8 [1,2,7,4,0,6,0,0,0,5,0] [] [] t10456 = true := by
  decide +kernel
def t10455 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t10455_ok : checkTreeNode 12 85 8 [1,2,0,4,0,6,0,0,0,5,0] [7] [] t10455 = true := by
  decide +kernel
def t4267 : CertTree := (.branch false t10462 [(2,t10463),(4,t10464),(5,t10465),(6,t10466),(7,t10467),(8,t10468)])
theorem t4267_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,0,0,5,6] [] [] t4267 = true := by
  dsimp only [t4267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10462_ok,t10463_ok,t10464_ok,t10465_ok,t10466_ok,t10467_ok,t10468_ok]
  decide +kernel
def t4266 : CertTree := (.dual 8 [(1,p 0xb96b50b5a4baa89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t4266_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,0,6,5,0] [] [] t4266 = true := by
  decide +kernel
def t4265 : CertTree := (.dual 8 [(1,p 0xb96b5172d282a89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t4265_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,6,0,5,0] [] [] t4265 = true := by
  decide +kernel
def t4264 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t4264_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,6,0,0,5,0] [] [] t4264 = true := by
  decide +kernel
def t4263 : CertTree := (.branch false t10455 [(2,t10456),(4,t10457),(6,t10458),(7,t10459),(8,t10460),(10,t10461)])
theorem t4263_ok : checkTreeNode 12 85 7 [1,2,0,4,0,6,0,0,0,5,0] [] [] t4263 = true := by
  dsimp only [t4263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10455_ok,t10456_ok,t10457_ok,t10458_ok,t10459_ok,t10460_ok,t10461_ok]
  decide +kernel
def t4262 : CertTree := (.dual 8 [(1,p 0xb96b5175d544731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t4262_ok : checkTreeNode 12 85 7 [1,2,0,4,6,0,0,0,0,5,0] [] [] t4262 = true := by
  decide +kernel
def t4261 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t4261_ok : checkTreeNode 12 85 7 [1,2,6,4,0,0,0,0,0,5,0] [] [] t4261 = true := by
  decide +kernel
def t4260 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t4260_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,0,0,5,0] [6] [] t4260 = true := by
  decide +kernel
def t1513 : CertTree := (.dual 9999 [(690,p 0x175d75d74c8314398834518828c2),(344,p 0x175d75d33c731439882c518828c2),(345,p 0x2eba689e318c),(345,p 0x175494a4318c),(345,p 0x5ca528318c)] [])
theorem t1513_ok : checkTreeNode 12 85 6 [1,2,0,5,4,0,0,0,0,0,0] [] [] t1513 = true := by
  decide +kernel
def t1512 : CertTree := (.dual 40 [(2,p 0x175d75d344731468a41852082902),(1,p 0x175d75d344731468a41842082102),(3,p 0x175d74d144731458841842082102),(1,p 0xbae9a689e318a),(4,p 0x2eba689e318c)] [])
theorem t1512_ok : checkTreeNode 12 85 6 [1,2,5,0,4,0,0,0,0,0,0] [] [] t1512 = true := by
  decide +kernel
def t1511 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f34518828c2),(1,p 0x2ebaeba688e628d2c418820c2),(2,p 0x2ebaeba288e628d24418820c2),(3,p 0x2ebae8a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t1511_ok : checkTreeNode 12 85 6 [1,2,0,0,4,0,0,0,0,0,0] [5] [] t1511 = true := by
  decide +kernel
def t1509 : CertTree := (.branch false t4260 [(2,t4261),(4,t4262),(5,t4263),(6,t4264),(7,t4265),(8,t4266),(10,t4267)])
theorem t1509_ok : checkTreeNode 12 85 6 [1,2,0,4,0,0,0,0,0,5,0] [] [] t1509 = true := by
  dsimp only [t1509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4260_ok,t4261_ok,t4262_ok,t4263_ok,t4264_ok,t4265_ok,t4266_ok,t4267_ok]
  decide +kernel
end Pure12L85
