import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40866 : Forces 13 101 9 [1,4,0,0,0,0,6,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step40867 : Forces 13 101 9 [1,4,8,0,0,0,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step84960 : Forces 13 101 10 [1,4,0,8,0,0,6,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step84961 : Forces 13 101 10 [1,4,9,8,0,0,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step146161 : Forces 13 101 11 [1,4,0,8,9,0,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146162 : Forces 13 101 11 [1,4,10,8,9,0,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0524e4483143988),(588,p 0x19316a2e52504473143188),(589,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step224777 : Forces 13 101 12 [1,4,0,8,9,10,6,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224778 : Forces 13 101 12 [1,4,11,8,9,10,6,7,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step224779 : Forces 13 101 12 [1,4,0,8,9,10,6,7,11,3,0,2] [] Required := by
  refine collision 3 6 6 10 27 ?_
  decide +kernel

theorem step224780 : Forces 13 101 12 [1,4,0,8,9,10,6,7,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146163 : Forces 13 101 11 [1,4,0,8,9,10,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224779⟩, True.intro⟩, step224780⟩, True.intro⟩
  decide +kernel

theorem step146164 : Forces 13 101 11 [1,4,0,8,9,0,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146165 : Forces 13 101 11 [1,4,0,8,9,0,6,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step84962 : Forces 13 101 10 [1,4,0,8,9,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146162⟩, True.intro⟩, True.intro⟩, step146163⟩, True.intro⟩, True.intro⟩, step146164⟩, True.intro⟩, step146165⟩, True.intro⟩
  decide +kernel

theorem step146166 : Forces 13 101 11 [1,4,0,8,0,9,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146167 : Forces 13 101 11 [1,4,10,8,0,9,6,7,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step224781 : Forces 13 101 12 [1,4,0,8,10,9,6,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224782 : Forces 13 101 12 [1,4,11,8,10,9,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224783 : Forces 13 101 12 [1,4,0,8,10,9,6,7,11,3,0,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step224784 : Forces 13 101 12 [1,4,0,8,10,9,6,7,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146168 : Forces 13 101 11 [1,4,0,8,10,9,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224783⟩, True.intro⟩, step224784⟩, True.intro⟩
  decide +kernel

theorem step146169 : Forces 13 101 11 [1,4,0,8,0,9,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146170 : Forces 13 101 11 [1,4,0,8,0,9,6,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84963 : Forces 13 101 10 [1,4,0,8,0,9,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146167⟩, True.intro⟩, step146168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146169⟩, True.intro⟩, step146170⟩, True.intro⟩
  decide +kernel

theorem step84964 : Forces 13 101 10 [1,4,0,8,0,0,6,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step146171 : Forces 13 101 11 [1,4,0,8,0,0,6,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step146172 : Forces 13 101 11 [1,4,10,8,0,0,6,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step441050 : Forces 13 101 16 [1,4,0,8,10,0,6,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448138 : Forces 13 101 17 [1,4,15,8,10,0,6,7,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step450228 : Forces 13 101 18 [1,4,15,8,10,16,6,7,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450229 : Forces 13 101 18 [1,4,15,8,10,16,6,7,17,3,9,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step448139 : Forces 13 101 17 [1,4,15,8,10,16,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step450228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448140 : Forces 13 101 17 [1,4,15,8,10,0,6,7,16,3,9,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step441051 : Forces 13 101 16 [1,4,15,8,10,0,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step448138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448139⟩, True.intro⟩, True.intro⟩, step448140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448141 : Forces 13 101 17 [1,4,0,8,10,15,6,7,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448142 : Forces 13 101 17 [1,4,16,8,10,15,6,7,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step448143 : Forces 13 101 17 [1,4,0,8,10,15,6,7,16,3,9,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step441052 : Forces 13 101 16 [1,4,0,8,10,15,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step448141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441053 : Forces 13 101 16 [1,4,0,8,10,0,6,7,15,3,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step423906 : Forces 13 101 15 [1,4,0,8,10,0,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step441050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441051⟩, True.intro⟩, True.intro⟩, step441052⟩, True.intro⟩, True.intro⟩, step441053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387160 : Forces 13 101 14 [1,4,0,8,10,0,6,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423906
  decide +kernel

theorem step318141 : Forces 13 101 13 [1,4,0,8,10,0,6,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387160
  decide +kernel

theorem step224785 : Forces 13 101 12 [1,4,0,8,10,0,6,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318141
  decide +kernel

theorem step146173 : Forces 13 101 11 [1,4,0,8,10,0,6,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224785
  decide +kernel

theorem step441054 : Forces 13 101 16 [1,4,0,8,0,10,6,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441055 : Forces 13 101 16 [1,4,15,8,0,10,6,7,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step441056 : Forces 13 101 16 [1,4,0,8,15,10,6,7,0,3,9,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step441057 : Forces 13 101 16 [1,4,0,8,0,10,6,7,15,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step423907 : Forces 13 101 15 [1,4,0,8,0,10,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step441054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441055⟩, True.intro⟩, step441056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387161 : Forces 13 101 14 [1,4,0,8,0,10,6,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423907
  decide +kernel

theorem step318142 : Forces 13 101 13 [1,4,0,8,0,10,6,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387161
  decide +kernel

theorem step224786 : Forces 13 101 12 [1,4,0,8,0,10,6,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318142
  decide +kernel

theorem step146174 : Forces 13 101 11 [1,4,0,8,0,10,6,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224786
  decide +kernel

theorem step146175 : Forces 13 101 11 [1,4,0,8,0,0,6,7,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step84965 : Forces 13 101 10 [1,4,0,8,0,0,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step146171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146172⟩, True.intro⟩, step146173⟩, step146174⟩, True.intro⟩, True.intro⟩, step146175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40868 : Forces 13 101 9 [1,4,0,8,0,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84961⟩, True.intro⟩, step84962⟩, step84963⟩, True.intro⟩, True.intro⟩, step84964⟩, True.intro⟩, step84965⟩, True.intro⟩
  decide +kernel

theorem step84966 : Forces 13 101 10 [1,4,0,0,8,0,6,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step84967 : Forces 13 101 10 [1,4,9,0,8,0,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step146176 : Forces 13 101 11 [1,4,0,9,8,0,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146177 : Forces 13 101 11 [1,4,10,9,8,0,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0524e4483143988),(588,p 0x19316a2e52504473143188),(589,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step224787 : Forces 13 101 12 [1,4,0,9,8,10,6,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224788 : Forces 13 101 12 [1,4,11,9,8,10,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224789 : Forces 13 101 12 [1,4,0,9,8,10,6,7,11,3,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step224790 : Forces 13 101 12 [1,4,0,9,8,10,6,7,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146178 : Forces 13 101 11 [1,4,0,9,8,10,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224789⟩, True.intro⟩, step224790⟩, True.intro⟩
  decide +kernel

theorem step146179 : Forces 13 101 11 [1,4,0,9,8,0,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146180 : Forces 13 101 11 [1,4,0,9,8,0,6,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step84968 : Forces 13 101 10 [1,4,0,9,8,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146177⟩, True.intro⟩, True.intro⟩, step146178⟩, True.intro⟩, True.intro⟩, step146179⟩, True.intro⟩, step146180⟩, True.intro⟩
  decide +kernel

theorem step146181 : Forces 13 101 11 [1,4,0,0,8,9,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146182 : Forces 13 101 11 [1,4,10,0,8,9,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step224791 : Forces 13 101 12 [1,4,0,10,8,9,6,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224792 : Forces 13 101 12 [1,4,11,10,8,9,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224793 : Forces 13 101 12 [1,4,0,10,8,9,6,7,11,3,0,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step224794 : Forces 13 101 12 [1,4,0,10,8,9,6,7,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146183 : Forces 13 101 11 [1,4,0,10,8,9,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224793⟩, True.intro⟩, step224794⟩, True.intro⟩
  decide +kernel

theorem step146184 : Forces 13 101 11 [1,4,0,0,8,9,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146185 : Forces 13 101 11 [1,4,0,0,8,9,6,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84969 : Forces 13 101 10 [1,4,0,0,8,9,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146182⟩, step146183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146184⟩, True.intro⟩, step146185⟩, True.intro⟩
  decide +kernel

theorem step84970 : Forces 13 101 10 [1,4,0,0,8,0,6,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step146186 : Forces 13 101 11 [1,4,0,0,8,0,6,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146187 : Forces 13 101 11 [1,4,10,0,8,0,6,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step441058 : Forces 13 101 16 [1,4,0,10,8,0,6,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448144 : Forces 13 101 17 [1,4,15,10,8,0,6,7,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448145 : Forces 13 101 17 [1,4,15,10,8,16,6,7,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step448146 : Forces 13 101 17 [1,4,15,10,8,0,6,7,16,3,9,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step441059 : Forces 13 101 16 [1,4,15,10,8,0,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step448144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448145⟩, True.intro⟩, True.intro⟩, step448146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448147 : Forces 13 101 17 [1,4,0,10,8,15,6,7,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448148 : Forces 13 101 17 [1,4,16,10,8,15,6,7,0,3,9,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step448149 : Forces 13 101 17 [1,4,0,10,8,15,6,7,16,3,9,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step441060 : Forces 13 101 16 [1,4,0,10,8,15,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step448147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441061 : Forces 13 101 16 [1,4,0,10,8,0,6,7,15,3,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step423908 : Forces 13 101 15 [1,4,0,10,8,0,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step441058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441059⟩, True.intro⟩, True.intro⟩, step441060⟩, True.intro⟩, True.intro⟩, step441061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387162 : Forces 13 101 14 [1,4,0,10,8,0,6,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423908
  decide +kernel

theorem step318143 : Forces 13 101 13 [1,4,0,10,8,0,6,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387162
  decide +kernel

theorem step224795 : Forces 13 101 12 [1,4,0,10,8,0,6,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318143
  decide +kernel

theorem step146188 : Forces 13 101 11 [1,4,0,10,8,0,6,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224795
  decide +kernel

theorem step146189 : Forces 13 101 11 [1,4,0,0,8,10,6,7,0,3,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step146190 : Forces 13 101 11 [1,4,0,0,8,0,6,7,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step84971 : Forces 13 101 10 [1,4,0,0,8,0,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step146186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146187⟩, step146188⟩, True.intro⟩, step146189⟩, True.intro⟩, True.intro⟩, step146190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40869 : Forces 13 101 9 [1,4,0,0,8,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84967⟩, step84968⟩, True.intro⟩, step84969⟩, True.intro⟩, True.intro⟩, step84970⟩, True.intro⟩, step84971⟩, True.intro⟩
  decide +kernel

theorem step84972 : Forces 13 101 10 [1,4,0,0,0,8,6,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step84973 : Forces 13 101 10 [1,4,9,0,0,8,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step146191 : Forces 13 101 11 [1,4,0,9,0,8,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146192 : Forces 13 101 11 [1,4,10,9,0,8,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step224796 : Forces 13 101 12 [1,4,0,9,10,8,6,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224797 : Forces 13 101 12 [1,4,11,9,10,8,6,7,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step224798 : Forces 13 101 12 [1,4,0,9,10,8,6,7,11,3,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step224799 : Forces 13 101 12 [1,4,0,9,10,8,6,7,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146193 : Forces 13 101 11 [1,4,0,9,10,8,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224798⟩, True.intro⟩, step224799⟩, True.intro⟩
  decide +kernel

theorem step146194 : Forces 13 101 11 [1,4,0,9,0,8,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146195 : Forces 13 101 11 [1,4,0,9,0,8,6,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step84974 : Forces 13 101 10 [1,4,0,9,0,8,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146192⟩, True.intro⟩, step146193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146194⟩, True.intro⟩, step146195⟩, True.intro⟩
  decide +kernel

theorem step146196 : Forces 13 101 11 [1,4,0,0,9,8,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146197 : Forces 13 101 11 [1,4,10,0,9,8,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step224800 : Forces 13 101 12 [1,4,0,10,9,8,6,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224801 : Forces 13 101 12 [1,4,11,10,9,8,6,7,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step224802 : Forces 13 101 12 [1,4,0,10,9,8,6,7,11,3,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step224803 : Forces 13 101 12 [1,4,0,10,9,8,6,7,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146198 : Forces 13 101 11 [1,4,0,10,9,8,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224802⟩, True.intro⟩, step224803⟩, True.intro⟩
  decide +kernel

theorem step146199 : Forces 13 101 11 [1,4,0,0,9,8,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146200 : Forces 13 101 11 [1,4,0,0,9,8,6,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step84975 : Forces 13 101 10 [1,4,0,0,9,8,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146197⟩, step146198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146199⟩, True.intro⟩, step146200⟩, True.intro⟩
  decide +kernel

theorem step84976 : Forces 13 101 10 [1,4,0,0,0,8,6,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84977 : Forces 13 101 10 [1,4,0,0,0,8,6,7,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40870 : Forces 13 101 9 [1,4,0,0,0,8,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84973⟩, step84974⟩, step84975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84976⟩, True.intro⟩, step84977⟩, True.intro⟩
  decide +kernel

theorem step40871 : Forces 13 101 9 [1,4,0,0,0,0,6,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step40872 : Forces 13 101 9 [1,4,0,0,0,0,6,7,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step18399 : Forces 13 101 8 [1,4,0,0,0,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step40866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40867⟩, step40868⟩, step40869⟩, step40870⟩, True.intro⟩, True.intro⟩, step40871⟩, True.intro⟩, step40872⟩, True.intro⟩
  decide +kernel

theorem step40873 : Forces 13 101 9 [1,4,0,0,0,0,6,0,7,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40874 : Forces 13 101 9 [1,4,8,0,0,0,6,0,7,3,0,2] [] Required := by
  refine priced 10003 [(333,p 0x64c5a862d254a41c99e78a41852082902),(223,p 0x64c5a862d254a41c99e58841842082102),(1111,p 0x64c5a862d254941c79e58841842082102),(1555,p 0x1a294a)] ?_
  decide +kernel

theorem step40875 : Forces 13 101 9 [1,4,0,8,0,0,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c89e394824418820c2),(834,p 0x64c5a862d254941c79e314824418820c2)] ?_
  decide +kernel

theorem step84978 : Forces 13 101 10 [1,4,0,0,8,0,6,0,7,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84979 : Forces 13 101 10 [1,4,9,0,8,0,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e44731468a41842082102),(417,p 0x3262d431692a4a0e3c731468a41842082102),(417,p 0xc98b50c5a4a92838f1cc5162106),(1250,p 0x318c)] ?_
  decide +kernel

theorem step84980 : Forces 13 101 10 [1,4,0,9,8,0,6,0,7,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step224804 : Forces 13 101 12 [1,4,0,0,8,9,6,0,7,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step224805 : Forces 13 101 12 [1,4,11,0,8,9,6,0,7,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224806 : Forces 13 101 12 [1,4,0,11,8,9,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c420c2c418820c2),(417,p 0x64c5a862d254a41c420c24418820c2),(417,p 0x3262d4316926420e24318818c2)] ?_
  decide +kernel

theorem step224807 : Forces 13 101 12 [1,4,0,0,8,9,6,11,7,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step224808 : Forces 13 101 12 [1,4,0,0,8,9,6,0,7,3,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step146201 : Forces 13 101 11 [1,4,0,0,8,9,6,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step224804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224805⟩, step224806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224807⟩, True.intro⟩, True.intro⟩, step224808⟩, True.intro⟩
  decide +kernel

theorem step84981 : Forces 13 101 10 [1,4,0,0,8,9,6,0,7,3,0,2] [] Required := by
  refine advance 8 10 ?_ step146201
  decide +kernel

theorem step84982 : Forces 13 101 10 [1,4,0,0,8,0,6,9,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step84983 : Forces 13 101 10 [1,4,0,0,8,0,6,0,7,3,9,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step40876 : Forces 13 101 9 [1,4,0,0,8,0,6,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step84978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84979⟩, step84980⟩, True.intro⟩, step84981⟩, True.intro⟩, step84982⟩, True.intro⟩, True.intro⟩, step84983⟩, True.intro⟩
  decide +kernel

theorem step84984 : Forces 13 101 10 [1,4,0,0,0,8,6,0,7,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step84985 : Forces 13 101 10 [1,4,9,0,0,8,6,0,7,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step84986 : Forces 13 101 10 [1,4,0,9,0,8,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step224809 : Forces 13 101 12 [1,4,0,0,9,8,6,0,7,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step224810 : Forces 13 101 12 [1,4,11,0,9,8,6,0,7,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0xc98b50c5a4a94838841868a41842082102),(227,p 0xc98b5084202108)] ?_
  decide +kernel

theorem step224811 : Forces 13 101 12 [1,4,0,11,9,8,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c420c2c418820c2),(417,p 0x64c5a862d254a41c420c24418820c2),(417,p 0x3262d4316926420e24318818c2)] ?_
  decide +kernel

theorem step224812 : Forces 13 101 12 [1,4,0,0,9,8,6,11,7,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step224813 : Forces 13 101 12 [1,4,0,0,9,8,6,0,7,3,11,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step146202 : Forces 13 101 11 [1,4,0,0,9,8,6,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step224809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224810⟩, step224811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224812⟩, True.intro⟩, True.intro⟩, step224813⟩, True.intro⟩
  decide +kernel

theorem step84987 : Forces 13 101 10 [1,4,0,0,9,8,6,0,7,3,0,2] [] Required := by
  refine advance 8 10 ?_ step146202
  decide +kernel

theorem step84988 : Forces 13 101 10 [1,4,0,0,0,8,6,9,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84989 : Forces 13 101 10 [1,4,0,0,0,8,6,0,7,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40877 : Forces 13 101 9 [1,4,0,0,0,8,6,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step84984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84985⟩, step84986⟩, step84987⟩, True.intro⟩, True.intro⟩, step84988⟩, True.intro⟩, True.intro⟩, step84989⟩, True.intro⟩
  decide +kernel

theorem step40878 : Forces 13 101 9 [1,4,0,0,0,0,6,8,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step40879 : Forces 13 101 9 [1,4,0,0,0,0,6,0,7,3,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18400 : Forces 13 101 8 [1,4,0,0,0,0,6,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step40873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40874⟩, step40875⟩, step40876⟩, step40877⟩, True.intro⟩, step40878⟩, True.intro⟩, True.intro⟩, step40879⟩, True.intro⟩
  decide +kernel

theorem step40880 : Forces 13 101 9 [1,4,0,0,0,0,6,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40881 : Forces 13 101 9 [1,4,8,0,0,0,6,0,0,3,7,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step224814 : Forces 13 101 12 [1,4,0,8,0,0,6,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step224815 : Forces 13 101 12 [1,4,11,8,0,0,6,0,0,3,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c79a2948),(1666,p 0x1344841c79a2948)] ?_
  decide +kernel

theorem step387163 : Forces 13 101 14 [1,4,0,8,11,0,6,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step387164 : Forces 13 101 14 [1,4,13,8,11,0,6,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c398c)] ?_
  decide +kernel

theorem step387165 : Forces 13 101 14 [1,4,0,8,11,13,6,0,0,3,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step387166 : Forces 13 101 14 [1,4,0,8,11,0,6,13,0,3,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387167 : Forces 13 101 14 [1,4,0,8,11,0,6,0,13,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step318144 : Forces 13 101 13 [1,4,0,8,11,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step387163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387164⟩, True.intro⟩, True.intro⟩, step387165⟩, True.intro⟩, step387166⟩, step387167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224816 : Forces 13 101 12 [1,4,0,8,11,0,6,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318144
  decide +kernel

theorem step387168 : Forces 13 101 14 [1,4,0,8,0,11,6,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step387169 : Forces 13 101 14 [1,4,13,8,0,11,6,0,0,3,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step423909 : Forces 13 101 15 [1,4,0,8,13,11,6,0,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423910 : Forces 13 101 15 [1,4,14,8,13,11,6,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step441062 : Forces 13 101 16 [1,4,0,8,13,11,6,14,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441063 : Forces 13 101 16 [1,4,15,8,13,11,6,14,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441064 : Forces 13 101 16 [1,4,0,8,13,11,6,14,15,3,7,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step423911 : Forces 13 101 15 [1,4,0,8,13,11,6,14,0,3,7,2] [] Required := by
  refine splitGap ?_ step441062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423912 : Forces 13 101 15 [1,4,0,8,13,11,6,0,14,3,7,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step387170 : Forces 13 101 14 [1,4,0,8,13,11,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step423909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423911⟩, step423912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423913 : Forces 13 101 15 [1,4,0,8,0,11,6,13,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423914 : Forces 13 101 15 [1,4,14,8,0,11,6,13,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step441065 : Forces 13 101 16 [1,4,0,8,14,11,6,13,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441066 : Forces 13 101 16 [1,4,15,8,14,11,6,13,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441067 : Forces 13 101 16 [1,4,0,8,14,11,6,13,15,3,7,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step423915 : Forces 13 101 15 [1,4,0,8,14,11,6,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step441065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423916 : Forces 13 101 15 [1,4,0,8,0,11,6,13,14,3,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step387171 : Forces 13 101 14 [1,4,0,8,0,11,6,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step423913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423914⟩, True.intro⟩, step423915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387172 : Forces 13 101 14 [1,4,0,8,0,11,6,0,13,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step318145 : Forces 13 101 13 [1,4,0,8,0,11,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step387168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387169⟩, True.intro⟩, step387170⟩, True.intro⟩, True.intro⟩, step387171⟩, step387172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224817 : Forces 13 101 12 [1,4,0,8,0,11,6,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318145
  decide +kernel

theorem step387173 : Forces 13 101 14 [1,4,0,8,0,0,6,11,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step387174 : Forces 13 101 14 [1,4,13,8,0,0,6,11,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step423917 : Forces 13 101 15 [1,4,0,8,13,0,6,11,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423918 : Forces 13 101 15 [1,4,14,8,13,0,6,11,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a4398c)] ?_
  decide +kernel

theorem step441068 : Forces 13 101 16 [1,4,0,8,13,14,6,11,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441069 : Forces 13 101 16 [1,4,15,8,13,14,6,11,0,3,7,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step441070 : Forces 13 101 16 [1,4,0,8,13,14,6,11,15,3,7,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step423919 : Forces 13 101 15 [1,4,0,8,13,14,6,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step441068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423920 : Forces 13 101 15 [1,4,0,8,13,0,6,11,14,3,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step387175 : Forces 13 101 14 [1,4,0,8,13,0,6,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step423917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423918⟩, True.intro⟩, True.intro⟩, step423919⟩, True.intro⟩, True.intro⟩, step423920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423921 : Forces 13 101 15 [1,4,0,8,0,13,6,11,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423922 : Forces 13 101 15 [1,4,14,8,0,13,6,11,0,3,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step441071 : Forces 13 101 16 [1,4,0,8,14,13,6,11,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441072 : Forces 13 101 16 [1,4,15,8,14,13,6,11,0,3,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441073 : Forces 13 101 16 [1,4,0,8,14,13,6,11,15,3,7,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step423923 : Forces 13 101 15 [1,4,0,8,14,13,6,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step441071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423924 : Forces 13 101 15 [1,4,0,8,0,13,6,11,14,3,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step387176 : Forces 13 101 14 [1,4,0,8,0,13,6,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step423921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423922⟩, True.intro⟩, step423923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387177 : Forces 13 101 14 [1,4,0,8,0,0,6,11,13,3,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step318146 : Forces 13 101 13 [1,4,0,8,0,0,6,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step387173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387174⟩, True.intro⟩, step387175⟩, step387176⟩, True.intro⟩, True.intro⟩, step387177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224818 : Forces 13 101 12 [1,4,0,8,0,0,6,11,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318146
  decide +kernel

theorem step224819 : Forces 13 101 12 [1,4,0,8,0,0,6,0,11,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x54841c79a294824418820c2),(1,p 0x44841c79a294824318818c2),(4,p 0x21081a294a)] ?_
  decide +kernel

theorem step146203 : Forces 13 101 11 [1,4,0,8,0,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step224814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224815⟩, True.intro⟩, step224816⟩, step224817⟩, True.intro⟩, step224818⟩, step224819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84990 : Forces 13 101 10 [1,4,0,8,0,0,6,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146203
  decide +kernel

theorem step40882 : Forces 13 101 9 [1,4,0,8,0,0,6,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step84990
  decide +kernel

theorem step224820 : Forces 13 101 12 [1,4,0,0,8,0,6,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step224821 : Forces 13 101 12 [1,4,11,0,8,0,6,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142108)] ?_
  decide +kernel

theorem step387178 : Forces 13 101 14 [1,4,0,11,8,0,6,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step387179 : Forces 13 101 14 [1,4,13,11,8,0,6,0,0,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x55121071e318a)] ?_
  decide +kernel

theorem step387180 : Forces 13 101 14 [1,4,0,11,8,13,6,0,0,3,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step387181 : Forces 13 101 14 [1,4,0,11,8,0,6,13,0,3,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387182 : Forces 13 101 14 [1,4,0,11,8,0,6,0,13,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step318147 : Forces 13 101 13 [1,4,0,11,8,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step387178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387179⟩, True.intro⟩, True.intro⟩, step387180⟩, True.intro⟩, step387181⟩, step387182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224822 : Forces 13 101 12 [1,4,0,11,8,0,6,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318147
  decide +kernel

theorem step224823 : Forces 13 101 12 [1,4,0,0,8,11,6,0,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0x32990838b1c318818c2),(2,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step224824 : Forces 13 101 12 [1,4,0,0,8,0,6,11,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0xa4a478c628b1c318818c2),(1,p 0x525218c61218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step224825 : Forces 13 101 12 [1,4,0,0,8,0,6,0,11,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step146204 : Forces 13 101 11 [1,4,0,0,8,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step224820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224821⟩, step224822⟩, True.intro⟩, step224823⟩, True.intro⟩, step224824⟩, step224825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84991 : Forces 13 101 10 [1,4,0,0,8,0,6,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146204
  decide +kernel

theorem step40883 : Forces 13 101 9 [1,4,0,0,8,0,6,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step84991
  decide +kernel

theorem step40884 : Forces 13 101 9 [1,4,0,0,0,8,6,0,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0xaa2420e34b1c318818c2),(1,p 0x2a42102c91c318818c2),(3,p 0x54842059218c6),(1,p 0x842059218c6),(2,p 0x2108162108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step40885 : Forces 13 101 9 [1,4,0,0,0,0,6,8,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x29291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step40886 : Forces 13 101 9 [1,4,0,0,0,0,6,0,8,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step18401 : Forces 13 101 8 [1,4,0,0,0,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step40880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40881⟩, step40882⟩, step40883⟩, step40884⟩, True.intro⟩, step40885⟩, step40886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18402 : Forces 13 101 8 [1,4,0,0,0,0,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
