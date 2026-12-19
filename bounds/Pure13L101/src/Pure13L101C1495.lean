import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41102 : Forces 13 101 9 [1,5,0,4,0,0,0,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step41103 : Forces 13 101 9 [1,5,8,4,0,0,0,0,0,3,7,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step41104 : Forces 13 101 9 [1,5,0,4,8,0,0,0,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41105 : Forces 13 101 9 [1,5,0,4,0,8,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x195511ce61a314824418820c2),(3333,p 0x44739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step225026 : Forces 13 101 12 [1,5,0,4,0,0,8,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step225027 : Forces 13 101 12 [1,5,11,4,0,0,8,0,0,3,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c79a2948),(1666,p 0x1344841c79a2948)] ?_
  decide +kernel

theorem step225028 : Forces 13 101 12 [1,5,0,4,11,0,8,0,0,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step387356 : Forces 13 101 14 [1,5,0,4,0,11,8,0,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step387357 : Forces 13 101 14 [1,5,13,4,0,11,8,0,0,3,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step424072 : Forces 13 101 15 [1,5,0,4,13,11,8,0,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step424073 : Forces 13 101 15 [1,5,14,4,13,11,8,0,0,3,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441185 : Forces 13 101 16 [1,5,0,4,13,11,8,14,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441186 : Forces 13 101 16 [1,5,15,4,13,11,8,14,0,3,7,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step441187 : Forces 13 101 16 [1,5,0,4,13,11,8,14,15,3,7,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step424074 : Forces 13 101 15 [1,5,0,4,13,11,8,14,0,3,7,2] [] Required := by
  refine splitGap ?_ step441185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424075 : Forces 13 101 15 [1,5,0,4,13,11,8,0,14,3,7,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step387358 : Forces 13 101 14 [1,5,0,4,13,11,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step424072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424074⟩, step424075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424076 : Forces 13 101 15 [1,5,0,4,0,11,8,13,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424077 : Forces 13 101 15 [1,5,14,4,0,11,8,13,0,3,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441188 : Forces 13 101 16 [1,5,0,4,14,11,8,13,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441189 : Forces 13 101 16 [1,5,15,4,14,11,8,13,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441190 : Forces 13 101 16 [1,5,0,4,14,11,8,13,15,3,7,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step424078 : Forces 13 101 15 [1,5,0,4,14,11,8,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step441188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424079 : Forces 13 101 15 [1,5,0,4,0,11,8,13,14,3,7,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step387359 : Forces 13 101 14 [1,5,0,4,0,11,8,13,0,3,7,2] [] Required := by
  refine splitGap ?_ step424076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424077⟩, True.intro⟩, step424078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387360 : Forces 13 101 14 [1,5,0,4,0,11,8,0,13,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1521071a314824418820c2),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step318317 : Forces 13 101 13 [1,5,0,4,0,11,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step387356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387357⟩, True.intro⟩, step387358⟩, True.intro⟩, True.intro⟩, step387359⟩, step387360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225029 : Forces 13 101 12 [1,5,0,4,0,11,8,0,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318317
  decide +kernel

theorem step387361 : Forces 13 101 14 [1,5,0,4,0,0,8,11,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step387362 : Forces 13 101 14 [1,5,13,4,0,0,8,11,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step424080 : Forces 13 101 15 [1,5,0,4,13,0,8,11,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424081 : Forces 13 101 15 [1,5,14,4,13,0,8,11,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441191 : Forces 13 101 16 [1,5,0,4,13,14,8,11,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441192 : Forces 13 101 16 [1,5,15,4,13,14,8,11,0,3,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441193 : Forces 13 101 16 [1,5,0,4,13,14,8,11,15,3,7,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step424082 : Forces 13 101 15 [1,5,0,4,13,14,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step441191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424083 : Forces 13 101 15 [1,5,0,4,13,0,8,11,14,3,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387363 : Forces 13 101 14 [1,5,0,4,13,0,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step424080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424081⟩, True.intro⟩, True.intro⟩, step424082⟩, True.intro⟩, True.intro⟩, step424083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424084 : Forces 13 101 15 [1,5,0,4,0,13,8,11,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424085 : Forces 13 101 15 [1,5,14,4,0,13,8,11,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441194 : Forces 13 101 16 [1,5,0,4,14,13,8,11,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441195 : Forces 13 101 16 [1,5,15,4,14,13,8,11,0,3,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441196 : Forces 13 101 16 [1,5,0,4,14,13,8,11,15,3,7,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step424086 : Forces 13 101 15 [1,5,0,4,14,13,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step441194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424087 : Forces 13 101 15 [1,5,0,4,0,13,8,11,14,3,7,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step387364 : Forces 13 101 14 [1,5,0,4,0,13,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step424084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424085⟩, True.intro⟩, step424086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387365 : Forces 13 101 14 [1,5,0,4,0,0,8,11,13,3,7,2] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step318318 : Forces 13 101 13 [1,5,0,4,0,0,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step387361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387362⟩, True.intro⟩, step387363⟩, step387364⟩, True.intro⟩, True.intro⟩, step387365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225030 : Forces 13 101 12 [1,5,0,4,0,0,8,11,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318318
  decide +kernel

theorem step225031 : Forces 13 101 12 [1,5,0,4,0,0,8,0,11,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x54841c79a294824418820c2),(1,p 0x44841c79a294824318818c2),(4,p 0x21081a294a)] ?_
  decide +kernel

theorem step146553 : Forces 13 101 11 [1,5,0,4,0,0,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step225026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225027⟩, True.intro⟩, step225028⟩, step225029⟩, True.intro⟩, step225030⟩, step225031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85268 : Forces 13 101 10 [1,5,0,4,0,0,8,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146553
  decide +kernel

theorem step41106 : Forces 13 101 9 [1,5,0,4,0,0,8,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85268
  decide +kernel

theorem step41107 : Forces 13 101 9 [1,5,0,4,0,0,0,8,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282279a294824418820c2),(5000,p 0x79a294a)] ?_
  decide +kernel

theorem step41108 : Forces 13 101 9 [1,5,0,4,0,0,0,0,8,3,7,2] [] Required := by
  refine priced 20 [(1,p 0xcaa99e39482c418820c2),(1,p 0xca679e31482c418820c2),(1,p 0xa9e79a314824418820c2),(3,p 0x79a294a)] ?_
  decide +kernel

theorem step18520 : Forces 13 101 8 [1,5,0,4,0,0,0,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41103⟩, True.intro⟩, step41104⟩, step41105⟩, step41106⟩, step41107⟩, step41108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3256 : Forces 13 101 6 [1,0,5,4,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(168,p 0x19316a32caeaa2414820a31a3082),(207,p 0x19316a32baa89e314818a3162882),(142,p 0x19316a32aa689e314818a3122082),(265,p 0x19316a32aa289e314818a3122082),(142,p 0x19316a32aa289e314814a3122082),(206,p 0x19316a32aa289a294814a3122082),(214,p 0x19316a2aaa2896294814a3122082),(142,p 0xc98b5154d144b14a4122082),(271,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step3257 : Forces 13 101 6 [1,0,0,4,5,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(765,p 0x19316a32caa89062883106962882),(102,p 0x19316a32aa288e62873105962882),(102,p 0x19316a32aa288e62873105922082),(102,p 0x19316a32aa278e62873105922082),(153,p 0x3262d44d13cd18c50a1082),(358,p 0x64c5a84a521ce70a1082)] ?_
  decide +kernel

end Pure13L101
