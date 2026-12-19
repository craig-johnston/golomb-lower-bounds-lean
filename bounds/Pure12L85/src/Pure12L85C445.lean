import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201673 : CertTree := (.conflictDup 1 4 8 11)
theorem t201673_ok : checkTreeNode 12 85 15 [1,2,14,5,8,9,7,12,11,4,6] [] [] t201673 = true := by
  decide +kernel
def t201672 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201672_ok : checkTreeNode 12 85 15 [1,2,0,5,8,9,7,12,11,4,6] [14] [] t201672 = true := by
  decide +kernel
def t186751 : CertTree := (.branch false t201672 [(2,t201673)])
theorem t186751_ok : checkTreeNode 12 85 14 [1,2,0,5,8,9,7,12,11,4,6] [] [] t186751 = true := by
  dsimp only [t186751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201672_ok,t201673_ok]
  decide +kernel
def t186750 : CertTree := (.conflictDup 3 5 8 11)
theorem t186750_ok : checkTreeNode 12 85 14 [1,2,0,5,13,7,9,11,8,4,6] [] [] t186750 = true := by
  decide +kernel
def t186749 : CertTree := (.conflictDup 2 4 8 11)
theorem t186749_ok : checkTreeNode 12 85 14 [1,2,13,5,0,7,9,11,8,4,6] [] [] t186749 = true := by
  decide +kernel
def t186748 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186748_ok : checkTreeNode 12 85 14 [1,2,0,5,0,7,9,11,8,4,6] [13] [] t186748 = true := by
  decide +kernel
def t186747 : CertTree := (.conflictDup 4 7 7 11)
theorem t186747_ok : checkTreeNode 12 85 14 [1,2,0,5,9,7,13,11,8,4,6] [] [] t186747 = true := by
  decide +kernel
def t186746 : CertTree := (.conflictDup 2 4 8 11)
theorem t186746_ok : checkTreeNode 12 85 14 [1,2,13,5,9,7,0,11,8,4,6] [] [] t186746 = true := by
  decide +kernel
def t186745 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186745_ok : checkTreeNode 12 85 14 [1,2,0,5,9,7,0,11,8,4,6] [13] [] t186745 = true := by
  decide +kernel
def t157984 : CertTree := (.conflictDup 3 5 8 10)
theorem t157984_ok : checkTreeNode 12 85 13 [1,2,0,5,11,9,8,7,12,4,6] [] [] t157984 = true := by
  decide +kernel
def t157983 : CertTree := (.conflictDup 0 3 6 8)
theorem t157983_ok : checkTreeNode 12 85 13 [1,2,12,5,11,9,8,7,0,4,6] [] [] t157983 = true := by
  decide +kernel
def t157982 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157982_ok : checkTreeNode 12 85 13 [1,2,0,5,11,9,8,7,0,4,6] [12] [] t157982 = true := by
  decide +kernel
def t157981 : CertTree := (.conflictDup 3 6 8 11)
theorem t157981_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,11,7,12,4,6] [] [] t157981 = true := by
  decide +kernel
def t157980 : CertTree := (.conflictDup 2 5 5 8)
theorem t157980_ok : checkTreeNode 12 85 13 [1,2,12,5,9,8,11,7,0,4,6] [] [] t157980 = true := by
  decide +kernel
def t157979 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157979_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,11,7,0,4,6] [12] [] t157979 = true := by
  decide +kernel
def t157978 : CertTree := (.conflictDup 3 6 8 11)
theorem t157978_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,11,7,12,4,6] [] [] t157978 = true := by
  decide +kernel
def t157977 : CertTree := (.conflictDup 1 5 5 8)
theorem t157977_ok : checkTreeNode 12 85 13 [1,2,12,5,8,9,11,7,0,4,6] [] [] t157977 = true := by
  decide +kernel
def t157976 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157976_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,11,7,0,4,6] [12] [] t157976 = true := by
  decide +kernel
def t157975 : CertTree := (.conflictDup 4 6 7 9)
theorem t157975_ok : checkTreeNode 12 85 13 [1,2,0,5,12,8,7,11,9,4,6] [] [] t157975 = true := by
  decide +kernel
def t157974 : CertTree := (.conflictDup 1 4 8 11)
theorem t157974_ok : checkTreeNode 12 85 13 [1,2,12,5,0,8,7,11,9,4,6] [] [] t157974 = true := by
  decide +kernel
def t157973 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157973_ok : checkTreeNode 12 85 13 [1,2,0,5,0,8,7,11,9,4,6] [12] [] t157973 = true := by
  decide +kernel
def t157972 : CertTree := (.conflictDup 3 6 8 11)
theorem t157972_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,7,11,12,4,6] [] [] t157972 = true := by
  decide +kernel
def t157971 : CertTree := (.conflictDup 2 5 5 8)
theorem t157971_ok : checkTreeNode 12 85 13 [1,2,12,5,9,8,7,11,0,4,6] [] [] t157971 = true := by
  decide +kernel
def t157970 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157970_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,7,11,0,4,6] [12] [] t157970 = true := by
  decide +kernel
def t157969 : CertTree := (.advance 3 5 t186751)
theorem t157969_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,7,12,11,4,6] [] [] t157969 = true := by
  dsimp only [t157969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186751_ok]
  decide +kernel
def t157968 : CertTree := (.conflictDup 0 3 8 10)
theorem t157968_ok : checkTreeNode 12 85 13 [1,2,12,5,8,9,7,0,11,4,6] [] [] t157968 = true := by
  decide +kernel
def t157967 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157967_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,7,0,11,4,6] [12] [] t157967 = true := by
  decide +kernel
def t157966 : CertTree := (.conflictDup 3 6 8 11)
theorem t157966_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,7,11,12,4,6] [] [] t157966 = true := by
  decide +kernel
def t157965 : CertTree := (.conflictDup 1 5 5 8)
theorem t157965_ok : checkTreeNode 12 85 13 [1,2,12,5,8,9,7,11,0,4,6] [] [] t157965 = true := by
  decide +kernel
def t157964 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157964_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,7,11,0,4,6] [12] [] t157964 = true := by
  decide +kernel
def t157963 : CertTree := (.branch false t186748 [(2,t186749),(4,t186750)])
theorem t157963_ok : checkTreeNode 12 85 13 [1,2,0,5,0,7,9,11,8,4,6] [] [] t157963 = true := by
  dsimp only [t157963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186748_ok,t186749_ok,t186750_ok]
  decide +kernel
def t157962 : CertTree := (.branch false t186745 [(2,t186746),(6,t186747)])
theorem t157962_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,0,11,8,4,6] [] [] t157962 = true := by
  dsimp only [t157962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186745_ok,t186746_ok,t186747_ok]
  decide +kernel
def t157961 : CertTree := (.conflictDup 5 7 8 11)
theorem t157961_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,12,8,9,4,6] [] [] t157961 = true := by
  decide +kernel
def t157960 : CertTree := (.conflictDup 1 4 8 11)
theorem t157960_ok : checkTreeNode 12 85 13 [1,2,12,5,11,7,0,8,9,4,6] [] [] t157960 = true := by
  decide +kernel
def t157959 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157959_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,0,8,9,4,6] [12] [] t157959 = true := by
  decide +kernel
def t157958 : CertTree := (.conflictDup 4 6 7 9)
theorem t157958_ok : checkTreeNode 12 85 13 [1,2,0,5,12,7,9,8,11,4,6] [] [] t157958 = true := by
  decide +kernel
def t157957 : CertTree := (.conflictDup 0 3 8 10)
theorem t157957_ok : checkTreeNode 12 85 13 [1,2,12,5,0,7,9,8,11,4,6] [] [] t157957 = true := by
  decide +kernel
def t157956 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157956_ok : checkTreeNode 12 85 13 [1,2,0,5,0,7,9,8,11,4,6] [12] [] t157956 = true := by
  decide +kernel
def t157955 : CertTree := (.conflictDup 4 6 8 10)
theorem t157955_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,11,8,12,4,6] [] [] t157955 = true := by
  decide +kernel
def t157954 : CertTree := (.conflictDup 1 4 6 8)
theorem t157954_ok : checkTreeNode 12 85 13 [1,2,12,5,9,7,11,8,0,4,6] [] [] t157954 = true := by
  decide +kernel
def t157953 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157953_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,11,8,0,4,6] [12] [] t157953 = true := by
  decide +kernel
def t157952 : CertTree := (.conflictDup 3 7 7 11)
theorem t157952_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,8,12,9,4,6] [] [] t157952 = true := by
  decide +kernel
def t157951 : CertTree := (.conflictDup 1 4 8 11)
theorem t157951_ok : checkTreeNode 12 85 13 [1,2,12,5,11,7,8,0,9,4,6] [] [] t157951 = true := by
  decide +kernel
def t157950 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157950_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,8,0,9,4,6] [12] [] t157950 = true := by
  decide +kernel
def t157949 : CertTree := (.conflictDup 3 5 8 10)
theorem t157949_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,8,9,12,4,6] [] [] t157949 = true := by
  decide +kernel
def t157948 : CertTree := (.conflictDup 2 4 6 8)
theorem t157948_ok : checkTreeNode 12 85 13 [1,2,12,5,11,7,8,9,0,4,6] [] [] t157948 = true := by
  decide +kernel
def t157947 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157947_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,8,9,0,4,6] [12] [] t157947 = true := by
  decide +kernel
def t157946 : CertTree := (.conflictDup 4 6 8 10)
theorem t157946_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,8,11,12,4,6] [] [] t157946 = true := by
  decide +kernel
def t157945 : CertTree := (.conflictDup 1 4 6 8)
theorem t157945_ok : checkTreeNode 12 85 13 [1,2,12,5,9,7,8,11,0,4,6] [] [] t157945 = true := by
  decide +kernel
def t157944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157944_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,8,11,0,4,6] [12] [] t157944 = true := by
  decide +kernel
def t118180 : CertTree := (.conflictDup 6 8 8 10)
theorem t118180_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,8,7,11,4,6] [] [] t118180 = true := by
  decide +kernel
def t118179 : CertTree := (.branch false t157982 [(2,t157983),(8,t157984)])
theorem t118179_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,8,7,0,4,6] [] [] t118179 = true := by
  dsimp only [t118179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157982_ok,t157983_ok,t157984_ok]
  decide +kernel
def t118178 : CertTree := (.dual 4 [(1,p 0x1725281a2948),(1,p 0x294a)] [])
theorem t118178_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,8,7,0,4,6] [] [] t118178 = true := by
  decide +kernel
def t118177 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118177_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,8,7,0,4,6] [11] [] t118177 = true := by
  decide +kernel
def t118176 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t118176_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,9,7,11,4,6] [] [] t118176 = true := by
  decide +kernel
def t118175 : CertTree := (.conflictDup 3 5 6 8)
theorem t118175_ok : checkTreeNode 12 85 12 [1,2,0,5,11,8,9,7,0,4,6] [] [] t118175 = true := by
  decide +kernel
def t118174 : CertTree := (.conflictDup 2 4 6 8)
theorem t118174_ok : checkTreeNode 12 85 12 [1,2,11,5,0,8,9,7,0,4,6] [] [] t118174 = true := by
  decide +kernel
def t118173 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118173_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,9,7,0,4,6] [11] [] t118173 = true := by
  decide +kernel
def t118172 : CertTree := (.conflictDup 3 6 7 10)
theorem t118172_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,0,7,11,4,6] [] [] t118172 = true := by
  decide +kernel
def t118171 : CertTree := (.branch false t157979 [(2,t157980),(8,t157981)])
theorem t118171_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,11,7,0,4,6] [] [] t118171 = true := by
  dsimp only [t118171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157979_ok,t157980_ok,t157981_ok]
  decide +kernel
def t118170 : CertTree := (.conflictDup 0 3 3 5)
theorem t118170_ok : checkTreeNode 12 85 12 [1,2,11,5,9,8,0,7,0,4,6] [] [] t118170 = true := by
  decide +kernel
def t118169 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118169_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,0,7,0,4,6] [11] [] t118169 = true := by
  decide +kernel
def t118168 : CertTree := (.conflictDup 3 6 7 10)
theorem t118168_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,0,7,11,4,6] [] [] t118168 = true := by
  decide +kernel
def t118167 : CertTree := (.branch false t157976 [(2,t157977),(8,t157978)])
theorem t118167_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,11,7,0,4,6] [] [] t118167 = true := by
  dsimp only [t118167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157976_ok,t157977_ok,t157978_ok]
  decide +kernel
def t118166 : CertTree := (.conflictDup 1 3 3 5)
theorem t118166_ok : checkTreeNode 12 85 12 [1,2,11,5,8,9,0,7,0,4,6] [] [] t118166 = true := by
  decide +kernel
def t118165 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118165_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,0,7,0,4,6] [11] [] t118165 = true := by
  decide +kernel
def t118164 : CertTree := (.conflictDup 6 8 8 11)
theorem t118164_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,11,8,4,6] [] [] t118164 = true := by
  decide +kernel
def t118163 : CertTree := (.conflictDup 3 5 5 7)
theorem t118163_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,7,0,8,4,6] [] [] t118163 = true := by
  decide +kernel
def t118162 : CertTree := (.conflictDup 1 4 8 11)
theorem t118162_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,7,0,8,4,6] [] [] t118162 = true := by
  decide +kernel
def t118161 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118161_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,0,8,4,6] [11] [] t118161 = true := by
  decide +kernel
def t118160 : CertTree := (.conflictDup 6 8 8 11)
theorem t118160_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,7,11,8,4,6] [] [] t118160 = true := by
  decide +kernel
def t118159 : CertTree := (.conflictDup 5 7 8 11)
theorem t118159_ok : checkTreeNode 12 85 12 [1,2,0,5,9,11,7,0,8,4,6] [] [] t118159 = true := by
  decide +kernel
def t118158 : CertTree := (.conflictDup 1 4 8 11)
theorem t118158_ok : checkTreeNode 12 85 12 [1,2,11,5,9,0,7,0,8,4,6] [] [] t118158 = true := by
  decide +kernel
def t118157 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118157_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,7,0,8,4,6] [11] [] t118157 = true := by
  decide +kernel
def t118156 : CertTree := (.conflictDup 6 8 8 10)
theorem t118156_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,8,11,4,6] [] [] t118156 = true := by
  decide +kernel
def t118155 : CertTree := (.conflictDup 3 5 5 7)
theorem t118155_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,7,8,0,4,6] [] [] t118155 = true := by
  decide +kernel
def t118154 : CertTree := (.conflictDup 2 4 5 7)
theorem t118154_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,7,8,0,4,6] [] [] t118154 = true := by
  decide +kernel
def t118153 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118153_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,8,0,4,6] [11] [] t118153 = true := by
  decide +kernel
def t118152 : CertTree := (.branch false t157973 [(2,t157974),(4,t157975)])
theorem t118152_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,7,11,9,4,6] [] [] t118152 = true := by
  dsimp only [t118152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157973_ok,t157974_ok,t157975_ok]
  decide +kernel
def t118151 : CertTree := (.conflictDup 4 6 8 11)
theorem t118151_ok : checkTreeNode 12 85 12 [1,2,0,5,11,8,7,0,9,4,6] [] [] t118151 = true := by
  decide +kernel
def t118150 : CertTree := (.conflictDup 0 4 8 11)
theorem t118150_ok : checkTreeNode 12 85 12 [1,2,11,5,0,8,7,0,9,4,6] [] [] t118150 = true := by
  decide +kernel
def t118149 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118149_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,7,0,9,4,6] [11] [] t118149 = true := by
  decide +kernel
def t118148 : CertTree := (.conflictDup 5 7 8 10)
theorem t118148_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,7,9,11,4,6] [] [] t118148 = true := by
  decide +kernel
def t118147 : CertTree := (.conflictDup 3 5 6 8)
theorem t118147_ok : checkTreeNode 12 85 12 [1,2,0,5,11,8,7,9,0,4,6] [] [] t118147 = true := by
  decide +kernel
def t118146 : CertTree := (.conflictDup 2 4 6 8)
theorem t118146_ok : checkTreeNode 12 85 12 [1,2,11,5,0,8,7,9,0,4,6] [] [] t118146 = true := by
  decide +kernel
def t118145 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118145_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,7,9,0,4,6] [11] [] t118145 = true := by
  decide +kernel
def t118144 : CertTree := (.conflictDup 5 7 8 10)
theorem t118144_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,7,0,11,4,6] [] [] t118144 = true := by
  decide +kernel
def t118143 : CertTree := (.branch false t157970 [(2,t157971),(8,t157972)])
theorem t118143_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,7,11,0,4,6] [] [] t118143 = true := by
  dsimp only [t118143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157970_ok,t157971_ok,t157972_ok]
  decide +kernel
def t118142 : CertTree := (.conflictDup 0 3 3 5)
theorem t118142_ok : checkTreeNode 12 85 12 [1,2,11,5,9,8,7,0,0,4,6] [] [] t118142 = true := by
  decide +kernel
def t118141 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118141_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,7,0,0,4,6] [11] [] t118141 = true := by
  decide +kernel
def t118140 : CertTree := (.branch false t157967 [(2,t157968),(7,t157969)])
theorem t118140_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,7,0,11,4,6] [] [] t118140 = true := by
  dsimp only [t118140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157967_ok,t157968_ok,t157969_ok]
  decide +kernel
def t118139 : CertTree := (.branch false t157964 [(2,t157965),(8,t157966)])
theorem t118139_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,7,11,0,4,6] [] [] t118139 = true := by
  dsimp only [t118139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157964_ok,t157965_ok,t157966_ok]
  decide +kernel
def t118138 : CertTree := (.conflictDup 2 4 5 7)
theorem t118138_ok : checkTreeNode 12 85 12 [1,2,11,5,8,9,7,0,0,4,6] [] [] t118138 = true := by
  decide +kernel
def t118137 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118137_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,7,0,0,4,6] [11] [] t118137 = true := by
  decide +kernel
def t118136 : CertTree := (.conflictDup 5 7 8 11)
theorem t118136_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,11,9,8,4,6] [] [] t118136 = true := by
  decide +kernel
def t118135 : CertTree := (.conflictDup 4 6 8 11)
theorem t118135_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,0,9,8,4,6] [] [] t118135 = true := by
  decide +kernel
def t118134 : CertTree := (.conflictDup 1 4 8 11)
theorem t118134_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,0,9,8,4,6] [] [] t118134 = true := by
  decide +kernel
def t118133 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118133_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,0,9,8,4,6] [11] [] t118133 = true := by
  decide +kernel
def t118132 : CertTree := (.advance 8 10 t157963)
theorem t118132_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,11,8,4,6] [] [] t118132 = true := by
  dsimp only [t118132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157963_ok]
  decide +kernel
def t118131 : CertTree := (.conflictDup 4 6 8 11)
theorem t118131_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,9,0,8,4,6] [] [] t118131 = true := by
  decide +kernel
def t118130 : CertTree := (.conflictDup 1 4 8 11)
theorem t118130_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,9,0,8,4,6] [] [] t118130 = true := by
  decide +kernel
def t118129 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118129_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,0,8,4,6] [11] [] t118129 = true := by
  decide +kernel
def t118128 : CertTree := (.advance 8 10 t157962)
theorem t118128_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,0,11,8,4,6] [] [] t118128 = true := by
  dsimp only [t118128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157962_ok]
  decide +kernel
def t118127 : CertTree := (.conflictDup 5 7 8 11)
theorem t118127_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,11,0,8,4,6] [] [] t118127 = true := by
  decide +kernel
def t118126 : CertTree := (.conflictDup 1 4 8 11)
theorem t118126_ok : checkTreeNode 12 85 12 [1,2,11,5,9,7,0,0,8,4,6] [] [] t118126 = true := by
  decide +kernel
def t118125 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t118125_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,0,0,8,4,6] [11] [] t118125 = true := by
  decide +kernel
def t118124 : CertTree := (.conflictDup 6 8 8 11)
theorem t118124_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,11,8,9,4,6] [] [] t118124 = true := by
  decide +kernel
def t118123 : CertTree := (.branch false t157959 [(2,t157960),(6,t157961)])
theorem t118123_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,0,8,9,4,6] [] [] t118123 = true := by
  dsimp only [t118123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157959_ok,t157960_ok,t157961_ok]
  decide +kernel
def t118122 : CertTree := (.conflictDup 0 4 8 11)
theorem t118122_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,0,8,9,4,6] [] [] t118122 = true := by
  decide +kernel
def t118121 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118121_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,0,8,9,4,6] [11] [] t118121 = true := by
  decide +kernel
def t118120 : CertTree := (.branch false t157956 [(2,t157957),(4,t157958)])
theorem t118120_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,8,11,4,6] [] [] t118120 = true := by
  dsimp only [t118120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157956_ok,t157957_ok,t157958_ok]
  decide +kernel
def t118119 : CertTree := (.conflictDup 3 5 5 7)
theorem t118119_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,9,8,0,4,6] [] [] t118119 = true := by
  decide +kernel
def t118118 : CertTree := (.conflictDup 2 4 5 7)
theorem t118118_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,9,8,0,4,6] [] [] t118118 = true := by
  decide +kernel
def t118117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118117_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,8,0,4,6] [11] [] t118117 = true := by
  decide +kernel
def t118116 : CertTree := (.conflictDup 3 6 8 11)
theorem t118116_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,0,8,11,4,6] [] [] t118116 = true := by
  decide +kernel
def t118115 : CertTree := (.branch false t157953 [(2,t157954),(8,t157955)])
theorem t118115_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,11,8,0,4,6] [] [] t118115 = true := by
  dsimp only [t118115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157953_ok,t157954_ok,t157955_ok]
  decide +kernel
def t118114 : CertTree := (.conflictDup 2 4 4 6)
theorem t118114_ok : checkTreeNode 12 85 12 [1,2,11,5,9,7,0,8,0,4,6] [] [] t118114 = true := by
  decide +kernel
def t118113 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118113_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,0,8,0,4,6] [11] [] t118113 = true := by
  decide +kernel
def t118112 : CertTree := (.conflictDup 6 8 8 11)
theorem t118112_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,8,11,9,4,6] [] [] t118112 = true := by
  decide +kernel
def t118111 : CertTree := (.branch false t157950 [(2,t157951),(7,t157952)])
theorem t118111_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,8,0,9,4,6] [] [] t118111 = true := by
  dsimp only [t118111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157950_ok,t157951_ok,t157952_ok]
  decide +kernel
def t118110 : CertTree := (.conflictDup 0 4 8 11)
theorem t118110_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,8,0,9,4,6] [] [] t118110 = true := by
  decide +kernel
def t118109 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118109_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,8,0,9,4,6] [11] [] t118109 = true := by
  decide +kernel
def t118108 : CertTree := (.conflictDup 5 7 8 10)
theorem t118108_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,8,9,11,4,6] [] [] t118108 = true := by
  decide +kernel
def t118107 : CertTree := (.branch false t157947 [(2,t157948),(8,t157949)])
theorem t118107_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,8,9,0,4,6] [] [] t118107 = true := by
  dsimp only [t118107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157947_ok,t157948_ok,t157949_ok]
  decide +kernel
def t118106 : CertTree := (.dual 4 [(1,p 0x1725281a2948),(1,p 0x294a)] [])
theorem t118106_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,8,9,0,4,6] [] [] t118106 = true := by
  decide +kernel
def t118105 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118105_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,8,9,0,4,6] [11] [] t118105 = true := by
  decide +kernel
def t118104 : CertTree := (.conflictDup 3 6 8 11)
theorem t118104_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,8,0,11,4,6] [] [] t118104 = true := by
  decide +kernel
def t118103 : CertTree := (.branch false t157944 [(2,t157945),(8,t157946)])
theorem t118103_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,8,11,0,4,6] [] [] t118103 = true := by
  dsimp only [t118103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157944_ok,t157945_ok,t157946_ok]
  decide +kernel
def t118102 : CertTree := (.conflictDup 2 4 4 6)
theorem t118102_ok : checkTreeNode 12 85 12 [1,2,11,5,9,7,8,0,0,4,6] [] [] t118102 = true := by
  decide +kernel
def t118101 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118101_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,8,0,0,4,6] [11] [] t118101 = true := by
  decide +kernel
def t118100 : CertTree := (.conflictDup 4 6 8 10)
theorem t118100_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,0,9,11,4,6] [] [] t118100 = true := by
  decide +kernel
def t118099 : CertTree := (.conflictDup 3 6 6 8)
theorem t118099_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,11,9,0,4,6] [] [] t118099 = true := by
  decide +kernel
def t118098 : CertTree := (.conflictDup 1 3 3 5)
theorem t118098_ok : checkTreeNode 12 85 12 [1,2,11,5,8,7,0,9,0,4,6] [] [] t118098 = true := by
  decide +kernel
def t118097 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118097_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,0,9,0,4,6] [11] [] t118097 = true := by
  decide +kernel
def t118096 : CertTree := (.conflictDup 4 6 8 10)
theorem t118096_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,9,0,11,4,6] [] [] t118096 = true := by
  decide +kernel
def t118095 : CertTree := (.conflictDup 3 6 6 8)
theorem t118095_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,9,11,0,4,6] [] [] t118095 = true := by
  decide +kernel
def t118094 : CertTree := (.conflictDup 2 4 5 7)
theorem t118094_ok : checkTreeNode 12 85 12 [1,2,11,5,8,7,9,0,0,4,6] [] [] t118094 = true := by
  decide +kernel
def t118093 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118093_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,9,0,0,4,6] [11] [] t118093 = true := by
  decide +kernel
def t118092 : CertTree := (.conflictDup 3 6 8 11)
theorem t118092_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,0,8,11,4,6] [] [] t118092 = true := by
  decide +kernel
def t118091 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t118091_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,11,8,0,4,6] [] [] t118091 = true := by
  decide +kernel
def t118090 : CertTree := (.conflictDup 2 4 4 6)
theorem t118090_ok : checkTreeNode 12 85 12 [1,2,11,5,7,9,0,8,0,4,6] [] [] t118090 = true := by
  decide +kernel
def t118089 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118089_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,0,8,0,4,6] [11] [] t118089 = true := by
  decide +kernel
def t118088 : CertTree := (.conflictDup 3 6 8 11)
theorem t118088_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,8,0,11,4,6] [] [] t118088 = true := by
  decide +kernel
def t118087 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t118087_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,8,11,0,4,6] [] [] t118087 = true := by
  decide +kernel
def t118086 : CertTree := (.conflictDup 2 4 4 6)
theorem t118086_ok : checkTreeNode 12 85 12 [1,2,11,5,7,9,8,0,0,4,6] [] [] t118086 = true := by
  decide +kernel
def t118085 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118085_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,8,0,0,4,6] [11] [] t118085 = true := by
  decide +kernel
def t118084 : CertTree := (.conflictDup 4 6 8 10)
theorem t118084_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,0,9,11,4,6] [] [] t118084 = true := by
  decide +kernel
def t118083 : CertTree := (.conflictDup 3 6 6 8)
theorem t118083_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,11,9,0,4,6] [] [] t118083 = true := by
  decide +kernel
def t118082 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t118082_ok : checkTreeNode 12 85 12 [1,2,11,5,7,8,0,9,0,4,6] [] [] t118082 = true := by
  decide +kernel
def t118081 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118081_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,0,9,0,4,6] [11] [] t118081 = true := by
  decide +kernel
def t118080 : CertTree := (.conflictDup 4 6 8 10)
theorem t118080_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,9,0,11,4,6] [] [] t118080 = true := by
  decide +kernel
def t118079 : CertTree := (.conflictDup 3 6 6 8)
theorem t118079_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,9,11,0,4,6] [] [] t118079 = true := by
  decide +kernel
def t118078 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t118078_ok : checkTreeNode 12 85 12 [1,2,11,5,7,8,9,0,0,4,6] [] [] t118078 = true := by
  decide +kernel
def t118077 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118077_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,9,0,0,4,6] [11] [] t118077 = true := by
  decide +kernel
def t80689 : CertTree := (.branch false t118177 [(2,t118178),(4,t118179),(8,t118180)])
theorem t80689_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,8,7,0,4,6] [] [] t80689 = true := by
  dsimp only [t80689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118177_ok,t118178_ok,t118179_ok,t118180_ok]
  decide +kernel
def t80688 : CertTree := (.branch false t118173 [(2,t118174),(4,t118175),(8,t118176)])
theorem t80688_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,9,7,0,4,6] [] [] t80688 = true := by
  dsimp only [t80688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118173_ok,t118174_ok,t118175_ok,t118176_ok]
  decide +kernel
def t80687 : CertTree := (.branch false t118169 [(2,t118170),(6,t118171),(8,t118172)])
theorem t80687_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,7,0,4,6] [] [] t80687 = true := by
  dsimp only [t80687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118169_ok,t118170_ok,t118171_ok,t118172_ok]
  decide +kernel
def t80686 : CertTree := (.branch false t118165 [(2,t118166),(6,t118167),(8,t118168)])
theorem t80686_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,0,7,0,4,6] [] [] t80686 = true := by
  dsimp only [t80686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118165_ok,t118166_ok,t118167_ok,t118168_ok]
  decide +kernel
def t80685 : CertTree := (.branch false t118161 [(2,t118162),(4,t118163),(7,t118164)])
theorem t80685_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,0,8,4,6] [] [] t80685 = true := by
  dsimp only [t80685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118161_ok,t118162_ok,t118163_ok,t118164_ok]
  decide +kernel
def t80684 : CertTree := (.branch false t118157 [(2,t118158),(5,t118159),(7,t118160)])
theorem t80684_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,7,0,8,4,6] [] [] t80684 = true := by
  dsimp only [t80684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118157_ok,t118158_ok,t118159_ok,t118160_ok]
  decide +kernel
def t80683 : CertTree := (.branch false t118153 [(2,t118154),(4,t118155),(8,t118156)])
theorem t80683_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,8,0,4,6] [] [] t80683 = true := by
  dsimp only [t80683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118153_ok,t118154_ok,t118155_ok,t118156_ok]
  decide +kernel
def t80682 : CertTree := (.branch false t118149 [(2,t118150),(4,t118151),(7,t118152)])
theorem t80682_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,7,0,9,4,6] [] [] t80682 = true := by
  dsimp only [t80682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118149_ok,t118150_ok,t118151_ok,t118152_ok]
  decide +kernel
def t80681 : CertTree := (.branch false t118145 [(2,t118146),(4,t118147),(8,t118148)])
theorem t80681_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,7,9,0,4,6] [] [] t80681 = true := by
  dsimp only [t80681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118145_ok,t118146_ok,t118147_ok,t118148_ok]
  decide +kernel
def t80680 : CertTree := (.branch false t118141 [(2,t118142),(7,t118143),(8,t118144)])
theorem t80680_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,7,0,0,4,6] [] [] t80680 = true := by
  dsimp only [t80680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118141_ok,t118142_ok,t118143_ok,t118144_ok]
  decide +kernel
def t80679 : CertTree := (.branch false t118137 [(2,t118138),(7,t118139),(8,t118140)])
theorem t80679_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,7,0,0,4,6] [] [] t80679 = true := by
  dsimp only [t80679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118137_ok,t118138_ok,t118139_ok,t118140_ok]
  decide +kernel
def t80678 : CertTree := (.branch false t118133 [(2,t118134),(4,t118135),(6,t118136)])
theorem t80678_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,9,8,4,6] [] [] t80678 = true := by
  dsimp only [t80678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118133_ok,t118134_ok,t118135_ok,t118136_ok]
  decide +kernel
def t80677 : CertTree := (.branch false t118129 [(2,t118130),(4,t118131),(7,t118132)])
theorem t80677_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,0,8,4,6] [] [] t80677 = true := by
  dsimp only [t80677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118129_ok,t118130_ok,t118131_ok,t118132_ok]
  decide +kernel
def t80676 : CertTree := (.branch false t118125 [(2,t118126),(6,t118127),(7,t118128)])
theorem t80676_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,0,0,8,4,6] [] [] t80676 = true := by
  dsimp only [t80676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118125_ok,t118126_ok,t118127_ok,t118128_ok]
  decide +kernel
def t80675 : CertTree := (.branch false t118121 [(2,t118122),(4,t118123),(6,t118124)])
theorem t80675_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,8,9,4,6] [] [] t80675 = true := by
  dsimp only [t80675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118121_ok,t118122_ok,t118123_ok,t118124_ok]
  decide +kernel
def t80674 : CertTree := (.branch false t118117 [(2,t118118),(4,t118119),(8,t118120)])
theorem t80674_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,8,0,4,6] [] [] t80674 = true := by
  dsimp only [t80674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118117_ok,t118118_ok,t118119_ok,t118120_ok]
  decide +kernel
def t80673 : CertTree := (.branch false t118113 [(2,t118114),(6,t118115),(8,t118116)])
theorem t80673_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,0,8,0,4,6] [] [] t80673 = true := by
  dsimp only [t80673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118113_ok,t118114_ok,t118115_ok,t118116_ok]
  decide +kernel
def t80672 : CertTree := (.branch false t118109 [(2,t118110),(4,t118111),(7,t118112)])
theorem t80672_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,8,0,9,4,6] [] [] t80672 = true := by
  dsimp only [t80672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118109_ok,t118110_ok,t118111_ok,t118112_ok]
  decide +kernel
def t80671 : CertTree := (.branch false t118105 [(2,t118106),(4,t118107),(8,t118108)])
theorem t80671_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,8,9,0,4,6] [] [] t80671 = true := by
  dsimp only [t80671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118105_ok,t118106_ok,t118107_ok,t118108_ok]
  decide +kernel
def t80670 : CertTree := (.branch false t118101 [(2,t118102),(7,t118103),(8,t118104)])
theorem t80670_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,8,0,0,4,6] [] [] t80670 = true := by
  dsimp only [t80670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118101_ok,t118102_ok,t118103_ok,t118104_ok]
  decide +kernel
def t80669 : CertTree := (.branch false t118097 [(2,t118098),(6,t118099),(8,t118100)])
theorem t80669_ok : checkTreeNode 12 85 11 [1,2,0,5,8,7,0,9,0,4,6] [] [] t80669 = true := by
  dsimp only [t80669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118097_ok,t118098_ok,t118099_ok,t118100_ok]
  decide +kernel
def t80668 : CertTree := (.branch false t118093 [(2,t118094),(7,t118095),(8,t118096)])
theorem t80668_ok : checkTreeNode 12 85 11 [1,2,0,5,8,7,9,0,0,4,6] [] [] t80668 = true := by
  dsimp only [t80668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118093_ok,t118094_ok,t118095_ok,t118096_ok]
  decide +kernel
def t80667 : CertTree := (.branch false t118089 [(2,t118090),(6,t118091),(8,t118092)])
theorem t80667_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,0,8,0,4,6] [] [] t80667 = true := by
  dsimp only [t80667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118089_ok,t118090_ok,t118091_ok,t118092_ok]
  decide +kernel
def t80666 : CertTree := (.branch false t118085 [(2,t118086),(7,t118087),(8,t118088)])
theorem t80666_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,8,0,0,4,6] [] [] t80666 = true := by
  dsimp only [t80666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118085_ok,t118086_ok,t118087_ok,t118088_ok]
  decide +kernel
def t80665 : CertTree := (.branch false t118081 [(2,t118082),(6,t118083),(8,t118084)])
theorem t80665_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,0,9,0,4,6] [] [] t80665 = true := by
  dsimp only [t80665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118081_ok,t118082_ok,t118083_ok,t118084_ok]
  decide +kernel
def t80664 : CertTree := (.branch false t118077 [(2,t118078),(7,t118079),(8,t118080)])
theorem t80664_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,9,0,0,4,6] [] [] t80664 = true := by
  dsimp only [t80664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118077_ok,t118078_ok,t118079_ok,t118080_ok]
  decide +kernel
def t44937 : CertTree := (.conflictDup 6 8 8 11)
theorem t44937_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,9,7,4,6] [] [] t44937 = true := by
  decide +kernel
def t44936 : CertTree := (.conflictDup 5 7 8 11)
theorem t44936_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,8,0,7,4,6] [] [] t44936 = true := by
  decide +kernel
def t44935 : CertTree := (.dual 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] [])
theorem t44935_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,8,0,7,4,6] [] [] t44935 = true := by
  decide +kernel
def t44934 : CertTree := (.conflictDup 0 4 8 11)
theorem t44934_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,8,0,7,4,6] [] [] t44934 = true := by
  decide +kernel
def t44933 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44933_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,0,7,4,6] [9] [] t44933 = true := by
  decide +kernel
def t44932 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t44932_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,9,7,4,6] [] [] t44932 = true := by
  decide +kernel
def t44931 : CertTree := (.conflictDup 5 7 8 11)
theorem t44931_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,0,7,4,6] [] [] t44931 = true := by
  decide +kernel
def t44930 : CertTree := (.conflictDup 4 6 8 11)
theorem t44930_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,0,7,4,6] [] [] t44930 = true := by
  decide +kernel
def t44929 : CertTree := (.conflictDup 0 4 8 11)
theorem t44929_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,0,7,4,6] [] [] t44929 = true := by
  decide +kernel
def t44928 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44928_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,0,7,4,6] [9] [] t44928 = true := by
  decide +kernel
def t44927 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t44927_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,7,9,4,6] [] [] t44927 = true := by
  decide +kernel
def t44926 : CertTree := (.advance 9 11 t80689)
theorem t44926_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,8,7,0,4,6] [] [] t44926 = true := by
  dsimp only [t44926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80689_ok]
  decide +kernel
def t44925 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44925_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,8,7,0,4,6] [] [] t44925 = true := by
  decide +kernel
def t44924 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t44924_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,8,7,0,4,6] [] [] t44924 = true := by
  decide +kernel
def t44923 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44923_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,7,0,4,6] [9] [] t44923 = true := by
  decide +kernel
def t44922 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t44922_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,7,9,4,6] [] [] t44922 = true := by
  decide +kernel
def t44921 : CertTree := (.advance 9 11 t80688)
theorem t44921_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,7,0,4,6] [] [] t44921 = true := by
  dsimp only [t44921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80688_ok]
  decide +kernel
def t44920 : CertTree := (.advance 9 11 t80687)
theorem t44920_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,7,0,4,6] [] [] t44920 = true := by
  dsimp only [t44920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80687_ok]
  decide +kernel
def t44919 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t44919_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,7,0,4,6] [] [] t44919 = true := by
  decide +kernel
def t44918 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44918_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,7,0,4,6] [9] [] t44918 = true := by
  decide +kernel
def t44917 : CertTree := (.conflictDup 3 5 8 10)
theorem t44917_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,0,7,9,4,6] [] [] t44917 = true := by
  decide +kernel
def t44916 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44916_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,9,7,0,4,6] [] [] t44916 = true := by
  decide +kernel
def t44915 : CertTree := (.advance 9 11 t80686)
theorem t44915_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,0,7,0,4,6] [] [] t44915 = true := by
  dsimp only [t44915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80686_ok]
  decide +kernel
def t44914 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t44914_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,0,7,0,4,6] [] [] t44914 = true := by
  decide +kernel
def t44913 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44913_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,0,7,0,4,6] [9] [] t44913 = true := by
  decide +kernel
def t44912 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t44912_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,9,8,4,6] [] [] t44912 = true := by
  decide +kernel
def t44911 : CertTree := (.advance 9 11 t80685)
theorem t44911_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,7,0,8,4,6] [] [] t44911 = true := by
  dsimp only [t44911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80685_ok]
  decide +kernel
def t44910 : CertTree := (.advance 9 11 t80684)
theorem t44910_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,7,0,8,4,6] [] [] t44910 = true := by
  dsimp only [t44910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80684_ok]
  decide +kernel
def t44909 : CertTree := (.conflictDup 0 3 8 10)
theorem t44909_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,7,0,8,4,6] [] [] t44909 = true := by
  decide +kernel
def t44908 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44908_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,0,8,4,6] [9] [] t44908 = true := by
  decide +kernel
def t44907 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t44907_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,8,9,4,6] [] [] t44907 = true := by
  decide +kernel
def t44906 : CertTree := (.advance 9 11 t80683)
theorem t44906_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,7,8,0,4,6] [] [] t44906 = true := by
  dsimp only [t44906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80683_ok]
  decide +kernel
def t44905 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44905_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,7,8,0,4,6] [] [] t44905 = true := by
  decide +kernel
def t44904 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t44904_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,7,8,0,4,6] [] [] t44904 = true := by
  decide +kernel
def t44903 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44903_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,8,0,4,6] [9] [] t44903 = true := by
  decide +kernel
def t44902 : CertTree := (.advance 9 11 t80682)
theorem t44902_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,0,9,4,6] [] [] t44902 = true := by
  dsimp only [t44902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80682_ok]
  decide +kernel
def t44901 : CertTree := (.advance 9 11 t80681)
theorem t44901_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,9,0,4,6] [] [] t44901 = true := by
  dsimp only [t44901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80681_ok]
  decide +kernel
def t44900 : CertTree := (.advance 9 11 t80680)
theorem t44900_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,7,0,0,4,6] [] [] t44900 = true := by
  dsimp only [t44900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80680_ok]
  decide +kernel
def t44899 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t44899_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,7,0,0,4,6] [] [] t44899 = true := by
  decide +kernel
def t44898 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44898_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,0,0,4,6] [9] [] t44898 = true := by
  decide +kernel
def t44897 : CertTree := (.conflictDup 3 5 8 10)
theorem t44897_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,0,9,4,6] [] [] t44897 = true := by
  decide +kernel
def t44896 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44896_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,9,0,4,6] [] [] t44896 = true := by
  decide +kernel
def t44895 : CertTree := (.advance 9 11 t80679)
theorem t44895_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,7,0,0,4,6] [] [] t44895 = true := by
  dsimp only [t44895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80679_ok]
  decide +kernel
def t44894 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t44894_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,7,0,0,4,6] [] [] t44894 = true := by
  decide +kernel
def t44893 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44893_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,0,0,4,6] [9] [] t44893 = true := by
  decide +kernel
def t44892 : CertTree := (.advance 9 11 t80678)
theorem t44892_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,9,8,4,6] [] [] t44892 = true := by
  dsimp only [t44892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80678_ok]
  decide +kernel
def t44891 : CertTree := (.advance 9 11 t80677)
theorem t44891_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,0,8,4,6] [] [] t44891 = true := by
  dsimp only [t44891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80677_ok]
  decide +kernel
def t44890 : CertTree := (.advance 9 11 t80676)
theorem t44890_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,0,8,4,6] [] [] t44890 = true := by
  dsimp only [t44890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80676_ok]
  decide +kernel
def t44889 : CertTree := (.conflictDup 0 3 8 10)
theorem t44889_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,0,8,4,6] [] [] t44889 = true := by
  decide +kernel
def t44888 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44888_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,0,8,4,6] [9] [] t44888 = true := by
  decide +kernel
def t44887 : CertTree := (.advance 9 11 t80675)
theorem t44887_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,8,9,4,6] [] [] t44887 = true := by
  dsimp only [t44887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80675_ok]
  decide +kernel
def t44886 : CertTree := (.advance 9 11 t80674)
theorem t44886_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,8,0,4,6] [] [] t44886 = true := by
  dsimp only [t44886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80674_ok]
  decide +kernel
def t44885 : CertTree := (.advance 9 11 t80673)
theorem t44885_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,8,0,4,6] [] [] t44885 = true := by
  dsimp only [t44885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80673_ok]
  decide +kernel
def t44884 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t44884_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,8,0,4,6] [] [] t44884 = true := by
  decide +kernel
def t44883 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44883_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,8,0,4,6] [9] [] t44883 = true := by
  decide +kernel
def t44882 : CertTree := (.advance 9 11 t80672)
theorem t44882_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,0,9,4,6] [] [] t44882 = true := by
  dsimp only [t44882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80672_ok]
  decide +kernel
def t44881 : CertTree := (.advance 9 11 t80671)
theorem t44881_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,9,0,4,6] [] [] t44881 = true := by
  dsimp only [t44881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80671_ok]
  decide +kernel
def t44880 : CertTree := (.advance 9 11 t80670)
theorem t44880_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,8,0,0,4,6] [] [] t44880 = true := by
  dsimp only [t44880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80670_ok]
  decide +kernel
def t44879 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t44879_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,8,0,0,4,6] [] [] t44879 = true := by
  decide +kernel
def t44878 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44878_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,0,0,4,6] [9] [] t44878 = true := by
  decide +kernel
def t44877 : CertTree := (.conflictDup 3 5 8 10)
theorem t44877_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,0,9,4,6] [] [] t44877 = true := by
  decide +kernel
def t44876 : CertTree := (.advance 9 11 t80669)
theorem t44876_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,9,0,4,6] [] [] t44876 = true := by
  dsimp only [t44876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80669_ok]
  decide +kernel
def t44875 : CertTree := (.advance 9 11 t80668)
theorem t44875_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,9,0,0,4,6] [] [] t44875 = true := by
  dsimp only [t44875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80668_ok]
  decide +kernel
def t44874 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t44874_ok : checkTreeNode 12 85 10 [1,2,9,5,8,7,0,0,0,4,6] [] [] t44874 = true := by
  decide +kernel
def t44873 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t44873_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,0,0,4,6] [9] [] t44873 = true := by
  decide +kernel
def t44872 : CertTree := (.dual 9 [(1,p 0x1544731439882c518828c2),(1,p 0x1e318c)] [])
theorem t44872_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,8,9,4,6] [] [] t44872 = true := by
  decide +kernel
def t44871 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44871_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,9,8,0,4,6] [] [] t44871 = true := by
  decide +kernel
def t44870 : CertTree := (.advance 9 11 t80667)
theorem t44870_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,0,8,0,4,6] [] [] t44870 = true := by
  dsimp only [t44870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80667_ok]
  decide +kernel
def t44869 : CertTree := (.conflictDup 0 3 3 5)
theorem t44869_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,0,8,0,4,6] [] [] t44869 = true := by
  decide +kernel
def t44868 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44868_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,8,0,4,6] [9] [] t44868 = true := by
  decide +kernel
def t44867 : CertTree := (.dual 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c)] [])
theorem t44867_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,0,9,4,6] [] [] t44867 = true := by
  decide +kernel
def t44866 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44866_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,9,0,4,6] [] [] t44866 = true := by
  decide +kernel
def t44865 : CertTree := (.advance 9 11 t80666)
theorem t44865_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,8,0,0,4,6] [] [] t44865 = true := by
  dsimp only [t44865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80666_ok]
  decide +kernel
def t44864 : CertTree := (.conflictDup 0 3 3 5)
theorem t44864_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,8,0,0,4,6] [] [] t44864 = true := by
  decide +kernel
def t44863 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44863_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,0,0,4,6] [9] [] t44863 = true := by
  decide +kernel
def t44862 : CertTree := (.dual 9 [(1,p 0x2e990730739439c82c518828c2),(2,p 0x2239ce)] [])
theorem t44862_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,0,9,4,6] [] [] t44862 = true := by
  decide +kernel
def t44861 : CertTree := (.advance 9 11 t80665)
theorem t44861_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,9,0,4,6] [] [] t44861 = true := by
  dsimp only [t44861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80665_ok]
  decide +kernel
def t44860 : CertTree := (.advance 9 11 t80664)
theorem t44860_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,9,0,0,4,6] [] [] t44860 = true := by
  dsimp only [t44860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80664_ok]
  decide +kernel
def t44859 : CertTree := (.conflictDup 0 3 3 5)
theorem t44859_ok : checkTreeNode 12 85 10 [1,2,9,5,7,8,0,0,0,4,6] [] [] t44859 = true := by
  decide +kernel
def t44858 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t44858_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,0,0,4,6] [9] [] t44858 = true := by
  decide +kernel
def t22796 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22796_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,8,7,4,6] [] [] t22796 = true := by
  decide +kernel
def t22795 : CertTree := (.branch false t44933 [(2,t44934),(4,t44935),(5,t44936),(7,t44937)])
theorem t22795_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,0,7,4,6] [] [] t22795 = true := by
  dsimp only [t22795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44933_ok,t44934_ok,t44935_ok,t44936_ok,t44937_ok]
  decide +kernel
def t22794 : CertTree := (.branch false t44928 [(2,t44929),(4,t44930),(6,t44931),(7,t44932)])
theorem t22794_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,0,7,4,6] [] [] t22794 = true := by
  dsimp only [t22794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44928_ok,t44929_ok,t44930_ok,t44931_ok,t44932_ok]
  decide +kernel
def t22793 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t22793_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,0,7,4,6] [] [] t22793 = true := by
  decide +kernel
def t22792 : CertTree := (.conflictDup 1 3 9 11)
theorem t22792_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,0,7,4,6] [] [] t22792 = true := by
  decide +kernel
def t22791 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t22791_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,0,7,4,6] [8] [] t22791 = true := by
  decide +kernel
def t22790 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22790_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,7,8,4,6] [] [] t22790 = true := by
  decide +kernel
def t22789 : CertTree := (.branch false t44923 [(2,t44924),(4,t44925),(5,t44926),(8,t44927)])
theorem t22789_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,7,0,4,6] [] [] t22789 = true := by
  dsimp only [t22789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44923_ok,t44924_ok,t44925_ok,t44926_ok,t44927_ok]
  decide +kernel
def t22788 : CertTree := (.branch false t44918 [(2,t44919),(4,t44920),(6,t44921),(8,t44922)])
theorem t22788_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,7,0,4,6] [] [] t22788 = true := by
  dsimp only [t22788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44918_ok,t44919_ok,t44920_ok,t44921_ok,t44922_ok]
  decide +kernel
def t22787 : CertTree := (.branch false t44913 [(2,t44914),(5,t44915),(6,t44916),(8,t44917)])
theorem t22787_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,7,0,4,6] [] [] t22787 = true := by
  dsimp only [t22787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44913_ok,t44914_ok,t44915_ok,t44916_ok,t44917_ok]
  decide +kernel
def t22786 : CertTree := (.conflictDup 1 3 9 11)
theorem t22786_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,7,0,4,6] [] [] t22786 = true := by
  decide +kernel
def t22785 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t22785_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,7,0,4,6] [8] [] t22785 = true := by
  decide +kernel
def t22784 : CertTree := (.branch false t44908 [(2,t44909),(4,t44910),(5,t44911),(7,t44912)])
theorem t22784_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,0,8,4,6] [] [] t22784 = true := by
  dsimp only [t22784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44908_ok,t44909_ok,t44910_ok,t44911_ok,t44912_ok]
  decide +kernel
def t22783 : CertTree := (.branch false t44903 [(2,t44904),(4,t44905),(5,t44906),(8,t44907)])
theorem t22783_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,8,0,4,6] [] [] t22783 = true := by
  dsimp only [t22783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44903_ok,t44904_ok,t44905_ok,t44906_ok,t44907_ok]
  decide +kernel
def t22782 : CertTree := (.branch false t44898 [(2,t44899),(4,t44900),(7,t44901),(8,t44902)])
theorem t22782_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,7,0,0,4,6] [] [] t22782 = true := by
  dsimp only [t22782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44898_ok,t44899_ok,t44900_ok,t44901_ok,t44902_ok]
  decide +kernel
def t22781 : CertTree := (.branch false t44893 [(2,t44894),(5,t44895),(7,t44896),(8,t44897)])
theorem t22781_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,7,0,0,4,6] [] [] t22781 = true := by
  dsimp only [t22781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44893_ok,t44894_ok,t44895_ok,t44896_ok,t44897_ok]
  decide +kernel
def t22780 : CertTree := (.conflictDup 1 3 9 11)
theorem t22780_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,7,0,0,4,6] [] [] t22780 = true := by
  decide +kernel
def t22779 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t22779_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,0,0,4,6] [8] [] t22779 = true := by
  decide +kernel
def t22778 : CertTree := (.branch false t44888 [(2,t44889),(4,t44890),(6,t44891),(7,t44892)])
theorem t22778_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,0,8,4,6] [] [] t22778 = true := by
  dsimp only [t22778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44888_ok,t44889_ok,t44890_ok,t44891_ok,t44892_ok]
  decide +kernel
def t22777 : CertTree := (.branch false t44883 [(2,t44884),(4,t44885),(6,t44886),(8,t44887)])
theorem t22777_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,8,0,4,6] [] [] t22777 = true := by
  dsimp only [t22777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44883_ok,t44884_ok,t44885_ok,t44886_ok,t44887_ok]
  decide +kernel
def t22776 : CertTree := (.branch false t44878 [(2,t44879),(4,t44880),(7,t44881),(8,t44882)])
theorem t22776_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,8,0,0,4,6] [] [] t22776 = true := by
  dsimp only [t22776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44878_ok,t44879_ok,t44880_ok,t44881_ok,t44882_ok]
  decide +kernel
def t22775 : CertTree := (.branch false t44873 [(2,t44874),(6,t44875),(7,t44876),(8,t44877)])
theorem t22775_ok : checkTreeNode 12 85 9 [1,2,0,5,8,7,0,0,0,4,6] [] [] t22775 = true := by
  dsimp only [t22775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44873_ok,t44874_ok,t44875_ok,t44876_ok,t44877_ok]
  decide +kernel
def t22774 : CertTree := (.conflictDup 1 3 9 11)
theorem t22774_ok : checkTreeNode 12 85 9 [1,2,8,5,0,7,0,0,0,4,6] [] [] t22774 = true := by
  decide +kernel
def t22773 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22773_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,0,0,4,6] [8] [] t22773 = true := by
  decide +kernel
def t22772 : CertTree := (.conflictDup 3 5 8 10)
theorem t22772_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,0,8,4,6] [] [] t22772 = true := by
  decide +kernel
def t22771 : CertTree := (.branch false t44868 [(2,t44869),(5,t44870),(6,t44871),(8,t44872)])
theorem t22771_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,8,0,4,6] [] [] t22771 = true := by
  dsimp only [t22771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44868_ok,t44869_ok,t44870_ok,t44871_ok,t44872_ok]
  decide +kernel
def t22770 : CertTree := (.branch false t44863 [(2,t44864),(5,t44865),(7,t44866),(8,t44867)])
theorem t22770_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,8,0,0,4,6] [] [] t22770 = true := by
  dsimp only [t22770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44863_ok,t44864_ok,t44865_ok,t44866_ok,t44867_ok]
  decide +kernel
def t22769 : CertTree := (.branch false t44858 [(2,t44859),(6,t44860),(7,t44861),(8,t44862)])
theorem t22769_ok : checkTreeNode 12 85 9 [1,2,0,5,7,8,0,0,0,4,6] [] [] t22769 = true := by
  dsimp only [t22769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44858_ok,t44859_ok,t44860_ok,t44861_ok,t44862_ok]
  decide +kernel
def t22768 : CertTree := (.conflictDup 1 3 9 11)
theorem t22768_ok : checkTreeNode 12 85 9 [1,2,8,5,7,0,0,0,0,4,6] [] [] t22768 = true := by
  decide +kernel
def t22767 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t22767_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,0,0,4,6] [8] [] t22767 = true := by
  decide +kernel
def t11014 : CertTree := (.branch false t22791 [(2,t22792),(4,t22793),(5,t22794),(6,t22795),(7,t22796)])
theorem t11014_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,7,4,6] [] [] t11014 = true := by
  dsimp only [t11014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22791_ok,t22792_ok,t22793_ok,t22794_ok,t22795_ok,t22796_ok]
  decide +kernel
def t11013 : CertTree := (.branch false t22785 [(2,t22786),(4,t22787),(5,t22788),(6,t22789),(8,t22790)])
theorem t11013_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,7,0,4,6] [] [] t11013 = true := by
  dsimp only [t11013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22785_ok,t22786_ok,t22787_ok,t22788_ok,t22789_ok,t22790_ok]
  decide +kernel
def t11012 : CertTree := (.branch false t22779 [(2,t22780),(4,t22781),(5,t22782),(7,t22783),(8,t22784)])
theorem t11012_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,7,0,0,4,6] [] [] t11012 = true := by
  dsimp only [t11012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22779_ok,t22780_ok,t22781_ok,t22782_ok,t22783_ok,t22784_ok]
  decide +kernel
def t11011 : CertTree := (.branch false t22773 [(2,t22774),(4,t22775),(6,t22776),(7,t22777),(8,t22778)])
theorem t11011_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,0,0,0,4,6] [] [] t11011 = true := by
  dsimp only [t11011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22773_ok,t22774_ok,t22775_ok,t22776_ok,t22777_ok,t22778_ok]
  decide +kernel
def t11010 : CertTree := (.branch false t22767 [(2,t22768),(5,t22769),(6,t22770),(7,t22771),(8,t22772)])
theorem t11010_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,0,0,0,4,6] [] [] t11010 = true := by
  dsimp only [t11010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22767_ok,t22768_ok,t22769_ok,t22770_ok,t22771_ok,t22772_ok]
  decide +kernel
def t11009 : CertTree := (.conflictDup 0 3 9 11)
theorem t11009_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,0,0,0,4,6] [] [] t11009 = true := by
  decide +kernel
def t11008 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t11008_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,0,4,6] [7] [] t11008 = true := by
  decide +kernel
def t4501 : CertTree := (.dual 10000 [(468,p 0xb96b5175d74c831478c41852082902),(292,p 0xb96b51755144731468a41852082902),(1345,p 0xb96b51544f3463142108),(877,p 0x2e5ad44d13c63182108),(293,p 0x5cb5a89a239ce),(877,p 0x172d6a2239ce)] [])
theorem t4501_ok : checkTreeNode 12 85 7 [1,2,6,0,5,0,0,0,0,4,0] [] [] t4501 = true := by
  decide +kernel
def t4500 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t4500_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,0,4,0] [6] [] t4500 = true := by
  decide +kernel
def t4499 : CertTree := (.branch false t11008 [(2,t11009),(4,t11010),(5,t11011),(6,t11012),(7,t11013),(8,t11014)])
theorem t4499_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,0,4,6] [] [] t4499 = true := by
  dsimp only [t4499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11008_ok,t11009_ok,t11010_ok,t11011_ok,t11012_ok,t11013_ok,t11014_ok]
  decide +kernel
end Pure12L85
