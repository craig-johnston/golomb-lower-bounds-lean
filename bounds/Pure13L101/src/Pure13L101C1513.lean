import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41500 : Forces 13 101 9 [1,5,0,0,0,0,4,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step85867 : Forces 13 101 10 [1,5,8,0,0,0,4,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step85868 : Forces 13 101 10 [1,5,8,9,0,0,4,7,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step147123 : Forces 13 101 11 [1,5,8,0,9,0,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147124 : Forces 13 101 11 [1,5,8,10,9,0,4,7,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step147125 : Forces 13 101 11 [1,5,8,0,9,10,4,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step147126 : Forces 13 101 11 [1,5,8,0,9,0,4,7,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step147127 : Forces 13 101 11 [1,5,8,0,9,0,4,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85869 : Forces 13 101 10 [1,5,8,0,9,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147124⟩, True.intro⟩, step147125⟩, True.intro⟩, True.intro⟩, step147126⟩, True.intro⟩, step147127⟩, True.intro⟩
  decide +kernel

theorem step85870 : Forces 13 101 10 [1,5,8,0,0,9,4,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step85871 : Forces 13 101 10 [1,5,8,0,0,0,4,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step85872 : Forces 13 101 10 [1,5,8,0,0,0,4,7,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41501 : Forces 13 101 9 [1,5,8,0,0,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85868⟩, step85869⟩, step85870⟩, True.intro⟩, True.intro⟩, step85871⟩, True.intro⟩, step85872⟩, True.intro⟩
  decide +kernel

theorem step85873 : Forces 13 101 10 [1,5,0,8,0,0,4,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85874 : Forces 13 101 10 [1,5,9,8,0,0,4,7,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step147128 : Forces 13 101 11 [1,5,0,8,9,0,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147129 : Forces 13 101 11 [1,5,10,8,9,0,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0524e4483143988),(588,p 0x19316a2e52504473143188),(589,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step147130 : Forces 13 101 11 [1,5,0,8,9,10,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147131 : Forces 13 101 11 [1,5,0,8,9,0,4,7,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step424254 : Forces 13 101 15 [1,5,0,8,9,0,4,7,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448254 : Forces 13 101 17 [1,5,14,8,9,0,4,7,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448255 : Forces 13 101 17 [1,5,14,8,9,16,4,7,0,3,10,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step448256 : Forces 13 101 17 [1,5,14,8,9,0,4,7,16,3,10,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step441313 : Forces 13 101 16 [1,5,14,8,9,0,4,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step448254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448255⟩, True.intro⟩, True.intro⟩, step448256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424255 : Forces 13 101 15 [1,5,14,8,9,0,4,7,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441313
  decide +kernel

theorem step448257 : Forces 13 101 17 [1,5,0,8,9,14,4,7,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450975 : Forces 13 101 20 [1,5,16,8,9,14,4,7,0,3,10,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450976 : Forces 13 101 20 [1,5,16,8,9,14,4,7,19,3,10,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step450798 : Forces 13 101 19 [1,5,16,8,9,14,4,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step450975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450274 : Forces 13 101 18 [1,5,16,8,9,14,4,7,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step450798
  decide +kernel

theorem step448258 : Forces 13 101 17 [1,5,16,8,9,14,4,7,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step450274
  decide +kernel

theorem step448259 : Forces 13 101 17 [1,5,0,8,9,14,4,7,16,3,10,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step441314 : Forces 13 101 16 [1,5,0,8,9,14,4,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step448257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424256 : Forces 13 101 15 [1,5,0,8,9,14,4,7,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441314
  decide +kernel

theorem step424257 : Forces 13 101 15 [1,5,0,8,9,0,4,7,14,3,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387479 : Forces 13 101 14 [1,5,0,8,9,0,4,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step424254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424255⟩, True.intro⟩, True.intro⟩, step424256⟩, True.intro⟩, True.intro⟩, step424257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318491 : Forces 13 101 13 [1,5,0,8,9,0,4,7,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387479
  decide +kernel

theorem step225252 : Forces 13 101 12 [1,5,0,8,9,0,4,7,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318491
  decide +kernel

theorem step147132 : Forces 13 101 11 [1,5,0,8,9,0,4,7,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step225252
  decide +kernel

theorem step85875 : Forces 13 101 10 [1,5,0,8,9,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147129⟩, True.intro⟩, True.intro⟩, step147130⟩, True.intro⟩, True.intro⟩, step147131⟩, True.intro⟩, step147132⟩, True.intro⟩
  decide +kernel

theorem step147133 : Forces 13 101 11 [1,5,0,8,0,9,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147134 : Forces 13 101 11 [1,5,10,8,0,9,4,7,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a326250292714931120a40e51862883142),(1389,p 0xc98b51529281a2948),(555,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step147135 : Forces 13 101 11 [1,5,0,8,10,9,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147136 : Forces 13 101 11 [1,5,0,8,0,9,4,7,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step147137 : Forces 13 101 11 [1,5,0,8,0,9,4,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85876 : Forces 13 101 10 [1,5,0,8,0,9,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147134⟩, True.intro⟩, step147135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147136⟩, True.intro⟩, step147137⟩, True.intro⟩
  decide +kernel

theorem step85877 : Forces 13 101 10 [1,5,0,8,0,0,4,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step85878 : Forces 13 101 10 [1,5,0,8,0,0,4,7,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41502 : Forces 13 101 9 [1,5,0,8,0,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85874⟩, True.intro⟩, step85875⟩, step85876⟩, True.intro⟩, True.intro⟩, step85877⟩, True.intro⟩, step85878⟩, True.intro⟩
  decide +kernel

theorem step85879 : Forces 13 101 10 [1,5,0,0,8,0,4,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step147138 : Forces 13 101 11 [1,5,9,0,8,0,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147139 : Forces 13 101 11 [1,5,9,10,8,0,4,7,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step147140 : Forces 13 101 11 [1,5,9,0,8,10,4,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147141 : Forces 13 101 11 [1,5,9,0,8,0,4,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step147142 : Forces 13 101 11 [1,5,9,0,8,0,4,7,0,3,10,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step85880 : Forces 13 101 10 [1,5,9,0,8,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147139⟩, True.intro⟩, step147140⟩, True.intro⟩, True.intro⟩, step147141⟩, True.intro⟩, step147142⟩, True.intro⟩
  decide +kernel

theorem step147143 : Forces 13 101 11 [1,5,0,9,8,0,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147144 : Forces 13 101 11 [1,5,10,9,8,0,4,7,0,3,0,2] [] Required := by
  refine priced 10001 [(1154,p 0x3262d464a4a0524e4483143988),(769,p 0xc98b5094a4318c)] ?_
  decide +kernel

theorem step147145 : Forces 13 101 11 [1,5,0,9,8,10,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(1154,p 0x3262d464a4a0524e2c418820c2),(384,p 0x64c5a8525224318818c2),(385,p 0x64c5a818c6)] ?_
  decide +kernel

theorem step147146 : Forces 13 101 11 [1,5,0,9,8,0,4,7,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step424258 : Forces 13 101 15 [1,5,0,9,8,0,4,7,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448260 : Forces 13 101 17 [1,5,14,9,8,0,4,7,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448261 : Forces 13 101 17 [1,5,14,9,8,16,4,7,0,3,10,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step448262 : Forces 13 101 17 [1,5,14,9,8,0,4,7,16,3,10,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step441315 : Forces 13 101 16 [1,5,14,9,8,0,4,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step448260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448261⟩, True.intro⟩, True.intro⟩, step448262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424259 : Forces 13 101 15 [1,5,14,9,8,0,4,7,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441315
  decide +kernel

theorem step448263 : Forces 13 101 17 [1,5,0,9,8,14,4,7,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448264 : Forces 13 101 17 [1,5,16,9,8,14,4,7,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step448265 : Forces 13 101 17 [1,5,0,9,8,14,4,7,16,3,10,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step441316 : Forces 13 101 16 [1,5,0,9,8,14,4,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step448263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424260 : Forces 13 101 15 [1,5,0,9,8,14,4,7,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441316
  decide +kernel

theorem step424261 : Forces 13 101 15 [1,5,0,9,8,0,4,7,14,3,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387480 : Forces 13 101 14 [1,5,0,9,8,0,4,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step424258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424259⟩, True.intro⟩, True.intro⟩, step424260⟩, True.intro⟩, True.intro⟩, step424261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318492 : Forces 13 101 13 [1,5,0,9,8,0,4,7,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387480
  decide +kernel

theorem step225253 : Forces 13 101 12 [1,5,0,9,8,0,4,7,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318492
  decide +kernel

theorem step147147 : Forces 13 101 11 [1,5,0,9,8,0,4,7,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step225253
  decide +kernel

theorem step85881 : Forces 13 101 10 [1,5,0,9,8,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147144⟩, True.intro⟩, True.intro⟩, step147145⟩, True.intro⟩, True.intro⟩, step147146⟩, True.intro⟩, step147147⟩, True.intro⟩
  decide +kernel

theorem step85882 : Forces 13 101 10 [1,5,0,0,8,9,4,7,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85883 : Forces 13 101 10 [1,5,0,0,8,0,4,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85884 : Forces 13 101 10 [1,5,0,0,8,0,4,7,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41503 : Forces 13 101 9 [1,5,0,0,8,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85880⟩, step85881⟩, True.intro⟩, step85882⟩, True.intro⟩, True.intro⟩, step85883⟩, True.intro⟩, step85884⟩, True.intro⟩
  decide +kernel

theorem step85885 : Forces 13 101 10 [1,5,0,0,0,8,4,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step85886 : Forces 13 101 10 [1,5,9,0,0,8,4,7,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step147148 : Forces 13 101 11 [1,5,0,9,0,8,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147149 : Forces 13 101 11 [1,5,10,9,0,8,4,7,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step147150 : Forces 13 101 11 [1,5,0,9,10,8,4,7,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step147151 : Forces 13 101 11 [1,5,0,9,0,8,4,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step147152 : Forces 13 101 11 [1,5,0,9,0,8,4,7,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85887 : Forces 13 101 10 [1,5,0,9,0,8,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147149⟩, True.intro⟩, step147150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147151⟩, True.intro⟩, step147152⟩, True.intro⟩
  decide +kernel

theorem step85888 : Forces 13 101 10 [1,5,0,0,9,8,4,7,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85889 : Forces 13 101 10 [1,5,0,0,0,8,4,7,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step85890 : Forces 13 101 10 [1,5,0,0,0,8,4,7,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41504 : Forces 13 101 9 [1,5,0,0,0,8,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85886⟩, step85887⟩, step85888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85889⟩, True.intro⟩, step85890⟩, True.intro⟩
  decide +kernel

theorem step41505 : Forces 13 101 9 [1,5,0,0,0,0,4,7,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41506 : Forces 13 101 9 [1,5,0,0,0,0,4,7,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18790 : Forces 13 101 8 [1,5,0,0,0,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41501⟩, step41502⟩, step41503⟩, step41504⟩, True.intro⟩, True.intro⟩, step41505⟩, True.intro⟩, step41506⟩, True.intro⟩
  decide +kernel

theorem step18791 : Forces 13 101 8 [1,5,0,0,0,0,4,0,7,3,0,2] [] Required := by
  refine priced 10001 [(870,p 0xc98b50c5a4a9483913cf2c418820c2),(217,p 0xc98b50c5a4a9483913cd2c418820c2),(326,p 0xc98b50c5a4a92838f3cb24318818c2),(109,p 0xc98b50c5a4990838f3cb24318818c2),(217,p 0x64c5a8890838f3c91c318818c2)] ?_
  decide +kernel

theorem step41507 : Forces 13 101 9 [1,5,0,0,0,0,4,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step41508 : Forces 13 101 9 [1,5,8,0,0,0,4,0,0,3,7,2] [] Required := by
  refine priced 5000 [(769,p 0x1544841c79a58841842082102),(385,p 0x1544841c79a2108),(769,p 0x1544841c7962108),(577,p 0x1544841c294a)] ?_
  decide +kernel

theorem step225254 : Forces 13 101 12 [1,5,0,8,0,0,4,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step225255 : Forces 13 101 12 [1,5,11,8,0,0,4,0,0,3,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c79a2948),(1666,p 0x1344841c79a2948)] ?_
  decide +kernel

theorem step387481 : Forces 13 101 14 [1,5,0,8,11,0,4,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step387482 : Forces 13 101 14 [1,5,13,8,11,0,4,0,0,3,7,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step424262 : Forces 13 101 15 [1,5,0,8,11,13,4,0,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step424263 : Forces 13 101 15 [1,5,14,8,11,13,4,0,0,3,7,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step441317 : Forces 13 101 16 [1,5,0,8,11,13,4,14,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441318 : Forces 13 101 16 [1,5,15,8,11,13,4,14,0,3,7,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step441319 : Forces 13 101 16 [1,5,0,8,11,13,4,14,15,3,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step424264 : Forces 13 101 15 [1,5,0,8,11,13,4,14,0,3,7,2] [] Required := by
  refine splitGap ?_ step441317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424265 : Forces 13 101 15 [1,5,0,8,11,13,4,0,14,3,7,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step387483 : Forces 13 101 14 [1,5,0,8,11,13,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step424262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424264⟩, step424265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424266 : Forces 13 101 15 [1,5,0,8,11,0,4,13,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424267 : Forces 13 101 15 [1,5,14,8,11,0,4,13,0,3,7,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step441320 : Forces 13 101 16 [1,5,0,8,11,14,4,13,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441321 : Forces 13 101 16 [1,5,15,8,11,14,4,13,0,3,7,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step441322 : Forces 13 101 16 [1,5,0,8,11,14,4,13,15,3,7,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step424268 : Forces 13 101 15 [1,5,0,8,11,14,4,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step441320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424269 : Forces 13 101 15 [1,5,0,8,11,0,4,13,14,3,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step387484 : Forces 13 101 14 [1,5,0,8,11,0,4,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step424266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424267⟩, True.intro⟩, True.intro⟩, step424268⟩, True.intro⟩, True.intro⟩, step424269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424270 : Forces 13 101 15 [1,5,0,8,11,0,4,0,13,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step424271 : Forces 13 101 15 [1,5,14,8,11,0,4,0,13,3,7,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step424272 : Forces 13 101 15 [1,5,0,8,11,14,4,0,13,3,7,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step441323 : Forces 13 101 16 [1,5,0,8,11,0,4,14,13,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441324 : Forces 13 101 16 [1,5,15,8,11,0,4,14,13,3,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step441325 : Forces 13 101 16 [1,5,0,8,11,15,4,14,13,3,7,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step424273 : Forces 13 101 15 [1,5,0,8,11,0,4,14,13,3,7,2] [] Required := by
  refine splitGap ?_ step441323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441324⟩, True.intro⟩, True.intro⟩, step441325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387485 : Forces 13 101 14 [1,5,0,8,11,0,4,0,13,3,7,2] [] Required := by
  refine splitGap ?_ step424270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424271⟩, True.intro⟩, True.intro⟩, step424272⟩, True.intro⟩, step424273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318493 : Forces 13 101 13 [1,5,0,8,11,0,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step387481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387482⟩, True.intro⟩, True.intro⟩, step387483⟩, True.intro⟩, step387484⟩, step387485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225256 : Forces 13 101 12 [1,5,0,8,11,0,4,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318493
  decide +kernel

theorem step225257 : Forces 13 101 12 [1,5,0,8,0,11,4,0,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x55121071629481c318818c2),(1,p 0x2a890838529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step225258 : Forces 13 101 12 [1,5,0,8,0,0,4,11,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0xa4a479629481c318818c2),(1,p 0x52523c529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step225259 : Forces 13 101 12 [1,5,0,8,0,0,4,0,11,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x54841c79a294824418820c2),(1,p 0x44841c79a294824318818c2),(4,p 0x21081a294a)] ?_
  decide +kernel

theorem step147153 : Forces 13 101 11 [1,5,0,8,0,0,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step225254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225255⟩, True.intro⟩, step225256⟩, step225257⟩, True.intro⟩, step225258⟩, step225259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85891 : Forces 13 101 10 [1,5,0,8,0,0,4,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step147153
  decide +kernel

theorem step41509 : Forces 13 101 9 [1,5,0,8,0,0,4,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85891
  decide +kernel

theorem step225260 : Forces 13 101 12 [1,5,0,0,8,0,4,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step225261 : Forces 13 101 12 [1,5,11,0,8,0,4,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x2a89083873182108)] ?_
  decide +kernel

theorem step387486 : Forces 13 101 14 [1,5,0,11,8,0,4,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step387487 : Forces 13 101 14 [1,5,13,11,8,0,4,0,0,3,7,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step387488 : Forces 13 101 14 [1,5,0,11,8,13,4,0,0,3,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step424274 : Forces 13 101 15 [1,5,0,11,8,0,4,13,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424275 : Forces 13 101 15 [1,5,14,11,8,0,4,13,0,3,7,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step424276 : Forces 13 101 15 [1,5,0,11,8,14,4,13,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x52521c318818c2),(1,p 0xa4a418c6)] ?_
  decide +kernel

theorem step424277 : Forces 13 101 15 [1,5,0,11,8,0,4,13,14,3,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step387489 : Forces 13 101 14 [1,5,0,11,8,0,4,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step424274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424275⟩, True.intro⟩, True.intro⟩, step424276⟩, True.intro⟩, True.intro⟩, step424277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424278 : Forces 13 101 15 [1,5,0,11,8,0,4,0,13,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step424279 : Forces 13 101 15 [1,5,14,11,8,0,4,0,13,3,7,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step424280 : Forces 13 101 15 [1,5,0,11,8,14,4,0,13,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] ?_
  decide +kernel

theorem step441326 : Forces 13 101 16 [1,5,0,11,8,0,4,14,13,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441327 : Forces 13 101 16 [1,5,15,11,8,0,4,14,13,3,7,2] [] Required := by
  refine collision 1 5 7 12 39 ?_
  decide +kernel

theorem step441328 : Forces 13 101 16 [1,5,0,11,8,15,4,14,13,3,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step424281 : Forces 13 101 15 [1,5,0,11,8,0,4,14,13,3,7,2] [] Required := by
  refine splitGap ?_ step441326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441327⟩, True.intro⟩, True.intro⟩, step441328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387490 : Forces 13 101 14 [1,5,0,11,8,0,4,0,13,3,7,2] [] Required := by
  refine splitGap ?_ step424278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424279⟩, True.intro⟩, True.intro⟩, step424280⟩, True.intro⟩, step424281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318494 : Forces 13 101 13 [1,5,0,11,8,0,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step387486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387487⟩, True.intro⟩, True.intro⟩, step387488⟩, True.intro⟩, step387489⟩, step387490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225262 : Forces 13 101 12 [1,5,0,11,8,0,4,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318494
  decide +kernel

theorem step225263 : Forces 13 101 12 [1,5,0,0,8,11,4,0,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0x32990838b1c318818c2),(2,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step225264 : Forces 13 101 12 [1,5,0,0,8,0,4,11,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0xa4a478c628b1c318818c2),(1,p 0x525218c61218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step225265 : Forces 13 101 12 [1,5,0,0,8,0,4,0,11,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step147154 : Forces 13 101 11 [1,5,0,0,8,0,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step225260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225261⟩, step225262⟩, True.intro⟩, step225263⟩, True.intro⟩, step225264⟩, step225265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85892 : Forces 13 101 10 [1,5,0,0,8,0,4,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step147154
  decide +kernel

theorem step41510 : Forces 13 101 9 [1,5,0,0,8,0,4,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85892
  decide +kernel

theorem step41511 : Forces 13 101 9 [1,5,0,0,0,8,4,0,0,3,7,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step41512 : Forces 13 101 9 [1,5,0,0,0,0,4,8,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41513 : Forces 13 101 9 [1,5,0,0,0,0,4,0,8,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step18792 : Forces 13 101 8 [1,5,0,0,0,0,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41508⟩, step41509⟩, step41510⟩, step41511⟩, True.intro⟩, step41512⟩, step41513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8660 : Forces 13 101 7 [1,0,5,0,0,0,4,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step41514 : Forces 13 101 9 [1,6,5,0,0,0,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step41515 : Forces 13 101 9 [1,6,5,8,0,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step41516 : Forces 13 101 9 [1,6,5,0,8,0,4,0,0,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8caa520e44831458a41842082102),(1,p 0x19316a2a890838f1cc5122106),(2,p 0x19316a2a890838f18c5122106),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step41517 : Forces 13 101 9 [1,6,5,0,0,8,4,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step41518 : Forces 13 101 9 [1,6,5,0,0,0,4,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step41519 : Forces 13 101 9 [1,6,5,0,0,0,4,0,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step41520 : Forces 13 101 9 [1,6,5,0,0,0,4,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18793 : Forces 13 101 8 [1,6,5,0,0,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41515⟩, step41516⟩, step41517⟩, True.intro⟩, step41518⟩, step41519⟩, True.intro⟩, step41520⟩, True.intro⟩
  decide +kernel

theorem step8661 : Forces 13 101 7 [1,6,5,0,0,0,4,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18793
  decide +kernel

theorem step8662 : Forces 13 101 7 [1,0,5,6,0,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(171,p 0xc98b51964c41caa241481ca3162882),(186,p 0xc98b51964c41c9a239481ca3162882),(586,p 0xc98b51954941c89e394814a3122082),(43,p 0xc98b51544841c89e314814a3122082),(500,p 0x64c5a8aa2420e3cb14a4122082),(185,p 0x64c5a8890838f14a50a1082)] ?_
  decide +kernel

theorem step18794 : Forces 13 101 8 [1,0,5,0,6,0,4,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step18795 : Forces 13 101 8 [1,7,5,0,6,0,4,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step18796 : Forces 13 101 8 [1,0,5,7,6,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step18797 : Forces 13 101 8 [1,0,5,0,6,7,4,0,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8cb2620e290614828f1c831a3082),(909,p 0x19316a2a890838b14830e1882),(454,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step41521 : Forces 13 101 9 [1,0,5,0,6,0,4,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step147155 : Forces 13 101 11 [1,8,5,0,6,0,4,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step147156 : Forces 13 101 11 [1,8,5,10,6,0,4,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step147157 : Forces 13 101 11 [1,8,5,0,6,10,4,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step147158 : Forces 13 101 11 [1,8,5,0,6,0,4,7,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step147159 : Forces 13 101 11 [1,8,5,0,6,0,4,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85893 : Forces 13 101 10 [1,8,5,0,6,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step147155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147156⟩, True.intro⟩, step147157⟩, True.intro⟩, True.intro⟩, step147158⟩, True.intro⟩, step147159⟩, True.intro⟩
  decide +kernel

theorem step41522 : Forces 13 101 9 [1,8,5,0,6,0,4,7,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step85893
  decide +kernel

theorem step41523 : Forces 13 101 9 [1,0,5,8,6,0,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41524 : Forces 13 101 9 [1,0,5,0,6,8,4,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41525 : Forces 13 101 9 [1,0,5,0,6,0,4,7,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41526 : Forces 13 101 9 [1,0,5,0,6,0,4,7,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18798 : Forces 13 101 8 [1,0,5,0,6,0,4,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41522⟩, True.intro⟩, step41523⟩, True.intro⟩, step41524⟩, True.intro⟩, True.intro⟩, step41525⟩, True.intro⟩, step41526⟩, True.intro⟩
  decide +kernel

theorem step18799 : Forces 13 101 8 [1,0,5,0,6,0,4,0,7,3,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step41527 : Forces 13 101 9 [1,0,5,0,6,0,4,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step41528 : Forces 13 101 9 [1,8,5,0,6,0,4,0,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41529 : Forces 13 101 9 [1,0,5,8,6,0,4,0,0,3,7,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step41530 : Forces 13 101 9 [1,0,5,0,6,8,4,0,0,3,7,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step41531 : Forces 13 101 9 [1,0,5,0,6,0,4,8,0,3,7,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step41532 : Forces 13 101 9 [1,0,5,0,6,0,4,0,8,3,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18800 : Forces 13 101 8 [1,0,5,0,6,0,4,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41528⟩, True.intro⟩, step41529⟩, True.intro⟩, step41530⟩, True.intro⟩, step41531⟩, step41532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8663 : Forces 13 101 7 [1,0,5,0,6,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18795⟩, True.intro⟩, step18796⟩, True.intro⟩, step18797⟩, True.intro⟩, step18798⟩, step18799⟩, True.intro⟩, step18800⟩, True.intro⟩
  decide +kernel

theorem step8664 : Forces 13 101 7 [1,0,5,0,0,6,4,0,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step18801 : Forces 13 101 8 [1,0,5,0,0,0,4,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step18802 : Forces 13 101 8 [1,7,5,0,0,0,4,6,0,3,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c94940a49c8a258a41842082102),(1111,p 0x64c5a8a94940949c89e58a41842082102),(223,p 0x19316a2a52502527227962106),(666,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step18803 : Forces 13 101 8 [1,0,5,7,0,0,4,6,0,3,0,2] [] Required := by
  refine priced 10002 [(368,p 0x64c5a8c98940c49caa2394818a3162882),(220,p 0x64c5a8c98940c49c8a2394818a3162882),(441,p 0x3262d45494a089e294814a3122082),(442,p 0x64c5a8525244d14a4122082)] ?_
  decide +kernel

theorem step41533 : Forces 13 101 9 [1,0,5,0,7,0,4,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41534 : Forces 13 101 9 [1,8,5,0,7,0,4,6,0,3,0,2] [] Required := by
  refine priced 10002 [(290,p 0x3262d464a4a0524e44831468a41852082902),(507,p 0x3262d464a4a0524e44831458a41842082102),(725,p 0x3262d454a4a04a4e44831458a41842082102),(579,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step41535 : Forces 13 101 9 [1,0,5,8,7,0,4,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41536 : Forces 13 101 9 [1,0,5,0,7,8,4,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41537 : Forces 13 101 9 [1,0,5,0,7,0,4,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41538 : Forces 13 101 9 [1,0,5,0,7,0,4,6,0,3,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step18804 : Forces 13 101 8 [1,0,5,0,7,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step41533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41534⟩, True.intro⟩, step41535⟩, True.intro⟩, step41536⟩, True.intro⟩, True.intro⟩, step41537⟩, True.intro⟩, step41538⟩, True.intro⟩
  decide +kernel

theorem step18805 : Forces 13 101 8 [1,0,5,0,0,7,4,6,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18806 : Forces 13 101 8 [1,0,5,0,0,0,4,6,7,3,0,2] [] Required := by
  refine collision 6 8 8 10 10 ?_
  decide +kernel

theorem step18807 : Forces 13 101 8 [1,0,5,0,0,0,4,6,0,3,7,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step8665 : Forces 13 101 7 [1,0,5,0,0,0,4,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18802⟩, True.intro⟩, step18803⟩, step18804⟩, step18805⟩, True.intro⟩, True.intro⟩, step18806⟩, True.intro⟩, step18807⟩, True.intro⟩
  decide +kernel

theorem step8666 : Forces 13 101 7 [1,0,5,0,0,0,4,0,6,3,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step8667 : Forces 13 101 7 [1,0,5,0,0,0,4,0,0,3,6,2] [] Required := by
  refine priced 10003 [(179,p 0x32c98839544f1c83162882),(357,p 0x32c98839344f1883162882),(1071,p 0x2a890838f34b10830e1882),(357,p 0x2a890838f34910830e1882)] ?_
  decide +kernel

theorem step3283 : Forces 13 101 6 [1,0,5,0,0,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8661⟩, True.intro⟩, step8662⟩, step8663⟩, step8664⟩, True.intro⟩, step8665⟩, step8666⟩, True.intro⟩, step8667⟩, True.intro⟩
  decide +kernel

end Pure13L101
