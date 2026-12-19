import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119315 : Forces 13 101 11 [1,7,0,4,0,0,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step119316 : Forces 13 101 11 [1,7,10,4,0,0,0,6,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step119317 : Forces 13 101 11 [1,7,0,4,10,0,0,6,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step277499 : Forces 13 101 13 [1,7,0,4,0,10,0,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277500 : Forces 13 101 13 [1,7,12,4,0,10,0,6,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x1929282241cc3462902946),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step362183 : Forces 13 101 14 [1,7,0,4,12,10,0,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step362184 : Forces 13 101 14 [1,7,13,4,12,10,0,6,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x1725282241cc)] ?_
  decide +kernel

theorem step435168 : Forces 13 101 16 [1,7,0,4,12,10,13,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435169 : Forces 13 101 16 [1,7,15,4,12,10,13,6,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step435170 : Forces 13 101 16 [1,7,0,4,12,10,13,6,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step410674 : Forces 13 101 15 [1,7,0,4,12,10,13,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362185 : Forces 13 101 14 [1,7,0,4,12,10,13,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410674
  decide +kernel

theorem step362186 : Forces 13 101 14 [1,7,0,4,12,10,0,6,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step277501 : Forces 13 101 13 [1,7,0,4,12,10,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step362183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362185⟩, True.intro⟩, step362186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362187 : Forces 13 101 14 [1,7,0,4,0,10,12,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435171 : Forces 13 101 16 [1,7,13,4,0,10,12,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435172 : Forces 13 101 16 [1,7,13,4,15,10,12,6,0,9,2,3] [] Required := by
  refine collision 0 4 4 6 25 ?_
  decide +kernel

theorem step435173 : Forces 13 101 16 [1,7,13,4,0,10,12,6,15,9,2,3] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step410675 : Forces 13 101 15 [1,7,13,4,0,10,12,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362188 : Forces 13 101 14 [1,7,13,4,0,10,12,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410675
  decide +kernel

theorem step435174 : Forces 13 101 16 [1,7,0,4,13,10,12,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435175 : Forces 13 101 16 [1,7,15,4,13,10,12,6,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step435176 : Forces 13 101 16 [1,7,0,4,13,10,12,6,15,9,2,3] [] Required := by
  refine collision 4 7 7 12 35 ?_
  decide +kernel

theorem step410676 : Forces 13 101 15 [1,7,0,4,13,10,12,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362189 : Forces 13 101 14 [1,7,0,4,13,10,12,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410676
  decide +kernel

theorem step362190 : Forces 13 101 14 [1,7,0,4,0,10,12,6,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step277502 : Forces 13 101 13 [1,7,0,4,0,10,12,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step362187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362188⟩, True.intro⟩, step362189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277503 : Forces 13 101 13 [1,7,0,4,0,10,0,6,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step189785 : Forces 13 101 12 [1,7,0,4,0,10,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step277499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277500⟩, True.intro⟩, step277501⟩, True.intro⟩, step277502⟩, True.intro⟩, step277503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119318 : Forces 13 101 11 [1,7,0,4,0,10,0,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189785
  decide +kernel

theorem step277504 : Forces 13 101 13 [1,7,0,4,0,0,10,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step277505 : Forces 13 101 13 [1,7,12,4,0,0,10,6,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277506 : Forces 13 101 13 [1,7,0,4,12,0,10,6,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step362191 : Forces 13 101 14 [1,7,0,4,0,12,10,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435177 : Forces 13 101 16 [1,7,13,4,0,12,10,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450586 : Forces 13 101 19 [1,7,13,4,15,12,10,6,0,9,2,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450587 : Forces 13 101 19 [1,7,13,4,15,12,10,6,18,9,2,3] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step449512 : Forces 13 101 18 [1,7,13,4,15,12,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step450586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445563 : Forces 13 101 17 [1,7,13,4,15,12,10,6,0,9,2,3] [] Required := by
  refine advance 2 4 ?_ step449512
  decide +kernel

theorem step435178 : Forces 13 101 16 [1,7,13,4,15,12,10,6,0,9,2,3] [] Required := by
  refine advance 6 8 ?_ step445563
  decide +kernel

theorem step435179 : Forces 13 101 16 [1,7,13,4,0,12,10,6,15,9,2,3] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step410677 : Forces 13 101 15 [1,7,13,4,0,12,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362192 : Forces 13 101 14 [1,7,13,4,0,12,10,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410677
  decide +kernel

theorem step435180 : Forces 13 101 16 [1,7,0,4,13,12,10,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435181 : Forces 13 101 16 [1,7,15,4,13,12,10,6,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step435182 : Forces 13 101 16 [1,7,0,4,13,12,10,6,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step410678 : Forces 13 101 15 [1,7,0,4,13,12,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362193 : Forces 13 101 14 [1,7,0,4,13,12,10,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410678
  decide +kernel

theorem step362194 : Forces 13 101 14 [1,7,0,4,0,12,10,6,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step277507 : Forces 13 101 13 [1,7,0,4,0,12,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step362191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362192⟩, True.intro⟩, step362193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277508 : Forces 13 101 13 [1,7,0,4,0,0,10,6,12,9,2,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step189786 : Forces 13 101 12 [1,7,0,4,0,0,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step277504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277505⟩, True.intro⟩, step277506⟩, step277507⟩, True.intro⟩, True.intro⟩, step277508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119319 : Forces 13 101 11 [1,7,0,4,0,0,10,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189786
  decide +kernel

theorem step119320 : Forces 13 101 11 [1,7,0,4,0,0,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step64791 : Forces 13 101 10 [1,7,0,4,0,0,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step119315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119316⟩, True.intro⟩, step119317⟩, step119318⟩, step119319⟩, True.intro⟩, step119320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30596 : Forces 13 101 9 [1,0,7,4,0,0,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step30597 : Forces 13 101 9 [1,8,7,4,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step30598 : Forces 13 101 9 [1,0,7,4,8,0,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(392,p 0x32c9894194c8314418820c31a3082),(294,p 0x32c989413447314318818c3162882),(294,p 0xcae4a504cf18c5122082),(393,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step64792 : Forces 13 101 10 [1,0,7,4,0,8,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64793 : Forces 13 101 10 [1,9,7,4,0,8,0,6,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x65725282641cc3462902946)] ?_
  decide +kernel

theorem step64794 : Forces 13 101 10 [1,0,7,4,9,8,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step119321 : Forces 13 101 11 [1,0,7,4,0,8,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119322 : Forces 13 101 11 [1,10,7,4,0,8,9,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step119323 : Forces 13 101 11 [1,0,7,4,10,8,9,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step119324 : Forces 13 101 11 [1,0,7,4,0,8,9,6,10,0,2,3] [] Required := by
  refine priced 9997 [(312,p 0x326292314822394818a3162882),(313,p 0x3262922d481e314814a3122082),(937,p 0x192d491a314814a3122082)] ?_
  decide +kernel

theorem step119325 : Forces 13 101 11 [1,0,7,4,0,8,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64795 : Forces 13 101 10 [1,0,7,4,0,8,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119322⟩, True.intro⟩, True.intro⟩, step119323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119324⟩, step119325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64796 : Forces 13 101 10 [1,0,7,4,0,8,0,6,9,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e622394818a3162882),(2,p 0x19314916a41324e61e314818a3122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step64797 : Forces 13 101 10 [1,0,7,4,0,8,0,6,0,9,2,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step30599 : Forces 13 101 9 [1,0,7,4,0,8,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64793⟩, True.intro⟩, True.intro⟩, step64794⟩, True.intro⟩, step64795⟩, True.intro⟩, step64796⟩, step64797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64798 : Forces 13 101 10 [1,0,7,4,0,0,8,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64799 : Forces 13 101 10 [1,9,7,4,0,0,8,6,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step64800 : Forces 13 101 10 [1,0,7,4,9,0,8,6,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step119326 : Forces 13 101 11 [1,0,7,4,0,9,8,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119327 : Forces 13 101 11 [1,10,7,4,0,9,8,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step119328 : Forces 13 101 11 [1,0,7,4,10,9,8,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step119329 : Forces 13 101 11 [1,0,7,4,0,9,8,6,10,0,2,3] [] Required := by
  refine priced 9997 [(312,p 0x326292314822394818a3162882),(313,p 0x3262922d481e314814a3122082),(937,p 0x192d491a314814a3122082)] ?_
  decide +kernel

theorem step119330 : Forces 13 101 11 [1,0,7,4,0,9,8,6,0,10,2,3] [] Required := by
  refine priced 10005 [(556,p 0x64c4a0624e25262241481ca3162882),(2777,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step64801 : Forces 13 101 10 [1,0,7,4,0,9,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119327⟩, True.intro⟩, True.intro⟩, step119328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119329⟩, step119330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64802 : Forces 13 101 10 [1,0,7,4,0,0,8,6,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step64803 : Forces 13 101 10 [1,0,7,4,0,0,8,6,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30600 : Forces 13 101 9 [1,0,7,4,0,0,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64799⟩, True.intro⟩, True.intro⟩, step64800⟩, step64801⟩, True.intro⟩, True.intro⟩, step64802⟩, step64803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30601 : Forces 13 101 9 [1,0,7,4,0,0,0,6,8,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x3262923148269a2394818a3162882),(1,p 0x32629231482699a314814a3122082),(1,p 0x192d492699a314814a3122082),(2,p 0x1929492689a294814a3122082)] ?_
  decide +kernel

theorem step30602 : Forces 13 101 9 [1,0,7,4,0,0,0,6,0,8,2,3] [] Required := by
  refine priced 8 [(1,p 0x192d282689e314818a3122082),(1,p 0x44d14a50a1082)] ?_
  decide +kernel

theorem step14024 : Forces 13 101 8 [1,0,7,4,0,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30597⟩, True.intro⟩, True.intro⟩, step30598⟩, step30599⟩, step30600⟩, True.intro⟩, step30601⟩, step30602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14025 : Forces 13 101 8 [1,0,0,4,7,0,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(202,p 0x65931283299062883106962882),(572,p 0x65931282689062883106962882),(202,p 0x65931282689062883105962882),(34,p 0x65931282688e62863105962882),(34,p 0x324a5244631848a1082),(33,p 0xc92948839c48a1082),(34,p 0x324a5220e70a1082)] ?_
  decide +kernel

theorem step30603 : Forces 13 101 9 [1,0,0,4,0,7,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step119331 : Forces 13 101 11 [1,8,0,4,0,7,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189787 : Forces 13 101 12 [1,8,10,4,0,7,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step189788 : Forces 13 101 12 [1,8,10,4,11,7,0,6,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step189789 : Forces 13 101 12 [1,8,10,4,0,7,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step277509 : Forces 13 101 13 [1,8,10,4,0,7,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277510 : Forces 13 101 13 [1,8,10,4,12,7,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step277511 : Forces 13 101 13 [1,8,10,4,0,7,12,6,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step277512 : Forces 13 101 13 [1,8,10,4,0,7,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189790 : Forces 13 101 12 [1,8,10,4,0,7,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277510⟩, True.intro⟩, step277511⟩, True.intro⟩, True.intro⟩, step277512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189791 : Forces 13 101 12 [1,8,10,4,0,7,0,6,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step119332 : Forces 13 101 11 [1,8,10,4,0,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189788⟩, True.intro⟩, step189789⟩, True.intro⟩, step189790⟩, step189791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189792 : Forces 13 101 12 [1,8,0,4,10,7,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189793 : Forces 13 101 12 [1,8,11,4,10,7,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step189794 : Forces 13 101 12 [1,8,0,4,10,7,11,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step189795 : Forces 13 101 12 [1,8,0,4,10,7,0,6,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step277513 : Forces 13 101 13 [1,8,0,4,10,7,0,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step277514 : Forces 13 101 13 [1,8,12,4,10,7,0,6,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435183 : Forces 13 101 16 [1,8,0,4,10,7,12,6,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435184 : Forces 13 101 16 [1,8,15,4,10,7,12,6,0,11,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step435185 : Forces 13 101 16 [1,8,0,4,10,7,12,6,15,11,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step410679 : Forces 13 101 15 [1,8,0,4,10,7,12,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step435183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362195 : Forces 13 101 14 [1,8,0,4,10,7,12,6,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410679
  decide +kernel

theorem step277515 : Forces 13 101 13 [1,8,0,4,10,7,12,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362195
  decide +kernel

theorem step435186 : Forces 13 101 16 [1,8,0,4,10,7,0,6,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435187 : Forces 13 101 16 [1,8,15,4,10,7,0,6,12,11,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step435188 : Forces 13 101 16 [1,8,0,4,10,7,15,6,12,11,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step410680 : Forces 13 101 15 [1,8,0,4,10,7,0,6,12,11,2,3] [] Required := by
  refine splitGap ?_ step435186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362196 : Forces 13 101 14 [1,8,0,4,10,7,0,6,12,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410680
  decide +kernel

theorem step277516 : Forces 13 101 13 [1,8,0,4,10,7,0,6,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362196
  decide +kernel

theorem step189796 : Forces 13 101 12 [1,8,0,4,10,7,0,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step277513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277515⟩, True.intro⟩, step277516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119333 : Forces 13 101 11 [1,8,0,4,10,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189794⟩, True.intro⟩, step189795⟩, step189796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189797 : Forces 13 101 12 [1,8,0,4,0,7,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189798 : Forces 13 101 12 [1,8,11,4,0,7,10,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step277517 : Forces 13 101 13 [1,8,0,4,11,7,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277518 : Forces 13 101 13 [1,8,12,4,11,7,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277519 : Forces 13 101 13 [1,8,0,4,11,7,10,6,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step277520 : Forces 13 101 13 [1,8,0,4,11,7,10,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189799 : Forces 13 101 12 [1,8,0,4,11,7,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277519⟩, step277520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189800 : Forces 13 101 12 [1,8,0,4,0,7,10,6,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189801 : Forces 13 101 12 [1,8,0,4,0,7,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119334 : Forces 13 101 11 [1,8,0,4,0,7,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189798⟩, True.intro⟩, step189799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189800⟩, step189801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189802 : Forces 13 101 12 [1,8,0,4,0,7,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277521 : Forces 13 101 13 [1,8,11,4,0,7,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277522 : Forces 13 101 13 [1,8,11,4,12,7,0,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277523 : Forces 13 101 13 [1,8,11,4,0,7,12,6,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step277524 : Forces 13 101 13 [1,8,11,4,0,7,0,6,10,12,2,3] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step189803 : Forces 13 101 12 [1,8,11,4,0,7,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277522⟩, True.intro⟩, step277523⟩, True.intro⟩, True.intro⟩, step277524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277525 : Forces 13 101 13 [1,8,0,4,11,7,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277526 : Forces 13 101 13 [1,8,12,4,11,7,0,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277527 : Forces 13 101 13 [1,8,0,4,11,7,12,6,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step277528 : Forces 13 101 13 [1,8,0,4,11,7,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step189804 : Forces 13 101 12 [1,8,0,4,11,7,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277527⟩, True.intro⟩, True.intro⟩, step277528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277529 : Forces 13 101 13 [1,8,0,4,0,7,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277530 : Forces 13 101 13 [1,8,12,4,0,7,11,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277531 : Forces 13 101 13 [1,8,0,4,12,7,11,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277532 : Forces 13 101 13 [1,8,0,4,0,7,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189805 : Forces 13 101 12 [1,8,0,4,0,7,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277530⟩, True.intro⟩, step277531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189806 : Forces 13 101 12 [1,8,0,4,0,7,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119335 : Forces 13 101 11 [1,8,0,4,0,7,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step189802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189803⟩, True.intro⟩, step189804⟩, True.intro⟩, step189805⟩, True.intro⟩, True.intro⟩, step189806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189807 : Forces 13 101 12 [1,8,0,4,0,7,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189808 : Forces 13 101 12 [1,8,11,4,0,7,0,6,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189809 : Forces 13 101 12 [1,8,0,4,11,7,0,6,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step362197 : Forces 13 101 14 [1,8,0,4,0,7,11,6,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362198 : Forces 13 101 14 [1,8,13,4,0,7,11,6,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step362199 : Forces 13 101 14 [1,8,0,4,13,7,11,6,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step362200 : Forces 13 101 14 [1,8,0,4,0,7,11,6,13,10,2,3] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step277533 : Forces 13 101 13 [1,8,0,4,0,7,11,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step362197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362198⟩, True.intro⟩, step362199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189810 : Forces 13 101 12 [1,8,0,4,0,7,11,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277533
  decide +kernel

theorem step189811 : Forces 13 101 12 [1,8,0,4,0,7,0,6,11,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119336 : Forces 13 101 11 [1,8,0,4,0,7,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step189807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189808⟩, True.intro⟩, step189809⟩, True.intro⟩, step189810⟩, True.intro⟩, step189811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64804 : Forces 13 101 10 [1,8,0,4,0,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119332⟩, True.intro⟩, step119333⟩, True.intro⟩, step119334⟩, True.intro⟩, step119335⟩, step119336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30604 : Forces 13 101 9 [1,8,0,4,0,7,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64804
  decide +kernel

theorem step64805 : Forces 13 101 10 [1,0,8,4,0,7,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64806 : Forces 13 101 10 [1,9,8,4,0,7,0,6,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x65725282641cc3462902946)] ?_
  decide +kernel

theorem step64807 : Forces 13 101 10 [1,0,8,4,9,7,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step119337 : Forces 13 101 11 [1,0,8,4,0,7,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119338 : Forces 13 101 11 [1,10,8,4,0,7,9,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step119339 : Forces 13 101 11 [1,0,8,4,10,7,9,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step119340 : Forces 13 101 11 [1,0,8,4,0,7,9,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step119341 : Forces 13 101 11 [1,0,8,4,0,7,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64808 : Forces 13 101 10 [1,0,8,4,0,7,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119338⟩, True.intro⟩, True.intro⟩, step119339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119340⟩, step119341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64809 : Forces 13 101 10 [1,0,8,4,0,7,0,6,9,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e622394818a3162882),(2,p 0x19314916a41324e61e314818a3122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step119342 : Forces 13 101 11 [1,0,8,4,0,7,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step119343 : Forces 13 101 11 [1,10,8,4,0,7,0,6,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119344 : Forces 13 101 11 [1,0,8,4,10,7,0,6,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step362201 : Forces 13 101 14 [1,0,8,4,0,7,10,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step362202 : Forces 13 101 14 [1,13,8,4,0,7,10,6,0,9,2,3] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step362203 : Forces 13 101 14 [1,0,8,4,13,7,10,6,0,9,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step362204 : Forces 13 101 14 [1,0,8,4,0,7,10,6,13,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step277534 : Forces 13 101 13 [1,0,8,4,0,7,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step362201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step362202⟩, True.intro⟩, True.intro⟩, step362203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189812 : Forces 13 101 12 [1,0,8,4,0,7,10,6,0,9,2,3] [] Required := by
  refine advance 2 4 ?_ step277534
  decide +kernel

theorem step119345 : Forces 13 101 11 [1,0,8,4,0,7,10,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189812
  decide +kernel

theorem step119346 : Forces 13 101 11 [1,0,8,4,0,7,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step64810 : Forces 13 101 10 [1,0,8,4,0,7,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step119342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119343⟩, True.intro⟩, True.intro⟩, step119344⟩, True.intro⟩, step119345⟩, True.intro⟩, step119346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30605 : Forces 13 101 9 [1,0,8,4,0,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64806⟩, True.intro⟩, True.intro⟩, step64807⟩, True.intro⟩, step64808⟩, True.intro⟩, step64809⟩, step64810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30606 : Forces 13 101 9 [1,0,0,4,8,7,0,6,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step64811 : Forces 13 101 10 [1,0,0,4,0,7,8,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step189813 : Forces 13 101 12 [1,9,0,4,0,7,8,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189814 : Forces 13 101 12 [1,9,11,4,0,7,8,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step189815 : Forces 13 101 12 [1,9,0,4,11,7,8,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step277535 : Forces 13 101 13 [1,9,0,4,0,7,8,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277536 : Forces 13 101 13 [1,9,12,4,0,7,8,6,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step277537 : Forces 13 101 13 [1,9,0,4,12,7,8,6,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step277538 : Forces 13 101 13 [1,9,0,4,0,7,8,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189816 : Forces 13 101 12 [1,9,0,4,0,7,8,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277536⟩, True.intro⟩, step277537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277539 : Forces 13 101 13 [1,9,0,4,0,7,8,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step277540 : Forces 13 101 13 [1,9,12,4,0,7,8,6,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277541 : Forces 13 101 13 [1,9,0,4,12,7,8,6,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277542 : Forces 13 101 13 [1,9,0,4,0,7,8,6,12,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step189817 : Forces 13 101 12 [1,9,0,4,0,7,8,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step277539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277540⟩, True.intro⟩, step277541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119347 : Forces 13 101 11 [1,9,0,4,0,7,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189814⟩, True.intro⟩, step189815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189816⟩, step189817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64812 : Forces 13 101 10 [1,9,0,4,0,7,8,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119347
  decide +kernel

theorem step119348 : Forces 13 101 11 [1,0,9,4,0,7,8,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119349 : Forces 13 101 11 [1,10,9,4,0,7,8,6,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x65325281a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step119350 : Forces 13 101 11 [1,0,9,4,10,7,8,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step189818 : Forces 13 101 12 [1,0,9,4,0,7,8,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step189819 : Forces 13 101 12 [1,11,9,4,0,7,8,6,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step189820 : Forces 13 101 12 [1,0,9,4,11,7,8,6,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step189821 : Forces 13 101 12 [1,0,9,4,0,7,8,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119351 : Forces 13 101 11 [1,0,9,4,0,7,8,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step189818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step189819⟩, True.intro⟩, True.intro⟩, step189820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119352 : Forces 13 101 11 [1,0,9,4,0,7,8,6,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64813 : Forces 13 101 10 [1,0,9,4,0,7,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119349⟩, True.intro⟩, True.intro⟩, step119350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119351⟩, step119352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64814 : Forces 13 101 10 [1,0,0,4,9,7,8,6,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xcb2625025271293094946962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step64815 : Forces 13 101 10 [1,0,0,4,0,7,8,6,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64816 : Forces 13 101 10 [1,0,0,4,0,7,8,6,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30607 : Forces 13 101 9 [1,0,0,4,0,7,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64812⟩, step64813⟩, True.intro⟩, step64814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64815⟩, step64816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64817 : Forces 13 101 10 [1,0,0,4,0,7,0,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step189822 : Forces 13 101 12 [1,9,0,4,0,7,0,6,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277543 : Forces 13 101 13 [1,9,11,4,0,7,0,6,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277544 : Forces 13 101 13 [1,9,11,4,12,7,0,6,8,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step277545 : Forces 13 101 13 [1,9,11,4,0,7,12,6,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step277546 : Forces 13 101 13 [1,9,11,4,0,7,0,6,8,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step189823 : Forces 13 101 12 [1,9,11,4,0,7,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step277543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277544⟩, True.intro⟩, step277545⟩, True.intro⟩, True.intro⟩, step277546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189824 : Forces 13 101 12 [1,9,0,4,11,7,0,6,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2)] ?_
  decide +kernel

theorem step277547 : Forces 13 101 13 [1,9,0,4,0,7,11,6,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277548 : Forces 13 101 13 [1,9,12,4,0,7,11,6,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step277549 : Forces 13 101 13 [1,9,0,4,12,7,11,6,8,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step277550 : Forces 13 101 13 [1,9,0,4,0,7,11,6,8,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189825 : Forces 13 101 12 [1,9,0,4,0,7,11,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step277547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277548⟩, True.intro⟩, step277549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189826 : Forces 13 101 12 [1,9,0,4,0,7,0,6,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119353 : Forces 13 101 11 [1,9,0,4,0,7,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step189822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189823⟩, True.intro⟩, step189824⟩, True.intro⟩, step189825⟩, True.intro⟩, True.intro⟩, step189826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64818 : Forces 13 101 10 [1,9,0,4,0,7,0,6,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119353
  decide +kernel

theorem step64819 : Forces 13 101 10 [1,0,9,4,0,7,0,6,8,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e622394818a3162882),(2,p 0x19314916a41324e61e314818a3122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step64820 : Forces 13 101 10 [1,0,0,4,9,7,0,6,8,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a41324e61272883906962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step64821 : Forces 13 101 10 [1,0,0,4,0,7,9,6,8,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64822 : Forces 13 101 10 [1,0,0,4,0,7,0,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30608 : Forces 13 101 9 [1,0,0,4,0,7,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step64817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64818⟩, step64819⟩, True.intro⟩, step64820⟩, True.intro⟩, step64821⟩, True.intro⟩, True.intro⟩, step64822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64823 : Forces 13 101 10 [1,0,0,4,0,7,0,6,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step64824 : Forces 13 101 10 [1,9,0,4,0,7,0,6,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step64825 : Forces 13 101 10 [1,0,9,4,0,7,0,6,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step64826 : Forces 13 101 10 [1,0,0,4,9,7,0,6,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step189827 : Forces 13 101 12 [1,0,0,4,0,7,9,6,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step410681 : Forces 13 101 15 [1,11,0,4,0,7,9,6,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410682 : Forces 13 101 15 [1,11,14,4,0,7,9,6,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step410683 : Forces 13 101 15 [1,11,0,4,14,7,9,6,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940a49c4a4c34418820c2),(2143,p 0x94a420c6)] ?_
  decide +kernel

theorem step410684 : Forces 13 101 15 [1,11,0,4,0,7,9,6,14,8,2,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step362205 : Forces 13 101 14 [1,11,0,4,0,7,9,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step410681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410682⟩, True.intro⟩, step410683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277551 : Forces 13 101 13 [1,11,0,4,0,7,9,6,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step362205
  decide +kernel

theorem step189828 : Forces 13 101 12 [1,11,0,4,0,7,9,6,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step277551
  decide +kernel

theorem step189829 : Forces 13 101 12 [1,0,11,4,0,7,9,6,0,8,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step189830 : Forces 13 101 12 [1,0,0,4,11,7,9,6,0,8,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step189831 : Forces 13 101 12 [1,0,0,4,0,7,9,6,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x4472905962882),(1,p 0x3c62904922082),(1,p 0x34529038e1882)] ?_
  decide +kernel

theorem step119354 : Forces 13 101 11 [1,0,0,4,0,7,9,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step189827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step189828⟩, step189829⟩, True.intro⟩, step189830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64827 : Forces 13 101 10 [1,0,0,4,0,7,9,6,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step119354
  decide +kernel

theorem step64828 : Forces 13 101 10 [1,0,0,4,0,7,0,6,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30609 : Forces 13 101 9 [1,0,0,4,0,7,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step64823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64824⟩, step64825⟩, True.intro⟩, step64826⟩, True.intro⟩, step64827⟩, True.intro⟩, step64828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14026 : Forces 13 101 8 [1,0,0,4,0,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30604⟩, step30605⟩, True.intro⟩, step30606⟩, True.intro⟩, step30607⟩, True.intro⟩, step30608⟩, step30609⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
