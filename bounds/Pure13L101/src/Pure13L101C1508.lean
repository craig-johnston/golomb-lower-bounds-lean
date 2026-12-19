import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8619 : Forces 13 101 7 [1,0,0,5,0,4,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step41389 : Forces 13 101 9 [1,6,0,5,0,4,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step41390 : Forces 13 101 9 [1,6,8,5,0,4,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step41391 : Forces 13 101 9 [1,6,0,5,8,4,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(440,p 0x64c5a8cb2a94730839441c834618830c2),(315,p 0x64c5a8cb2990730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step85681 : Forces 13 101 10 [1,6,0,5,0,4,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85682 : Forces 13 101 10 [1,6,9,5,0,4,8,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85683 : Forces 13 101 10 [1,6,0,5,9,4,8,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step146935 : Forces 13 101 11 [1,6,0,5,0,4,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146936 : Forces 13 101 11 [1,6,10,5,0,4,8,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146937 : Forces 13 101 11 [1,6,0,5,10,4,8,9,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146938 : Forces 13 101 11 [1,6,0,5,0,4,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146939 : Forces 13 101 11 [1,6,0,5,0,4,8,9,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85684 : Forces 13 101 10 [1,6,0,5,0,4,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146936⟩, True.intro⟩, step146937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146938⟩, True.intro⟩, step146939⟩, True.intro⟩
  decide +kernel

theorem step85685 : Forces 13 101 10 [1,6,0,5,0,4,8,0,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step85686 : Forces 13 101 10 [1,6,0,5,0,4,8,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step41392 : Forces 13 101 9 [1,6,0,5,0,4,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85682⟩, True.intro⟩, step85683⟩, True.intro⟩, True.intro⟩, step85684⟩, step85685⟩, True.intro⟩, step85686⟩, True.intro⟩
  decide +kernel

theorem step85687 : Forces 13 101 10 [1,6,0,5,0,4,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85688 : Forces 13 101 10 [1,6,9,5,0,4,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85689 : Forces 13 101 10 [1,6,0,5,9,4,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step146940 : Forces 13 101 11 [1,6,0,5,0,4,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146941 : Forces 13 101 11 [1,6,10,5,0,4,9,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146942 : Forces 13 101 11 [1,6,0,5,10,4,9,8,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146943 : Forces 13 101 11 [1,6,0,5,0,4,9,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146944 : Forces 13 101 11 [1,6,0,5,0,4,9,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85690 : Forces 13 101 10 [1,6,0,5,0,4,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146941⟩, True.intro⟩, step146942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146943⟩, True.intro⟩, step146944⟩, True.intro⟩
  decide +kernel

theorem step85691 : Forces 13 101 10 [1,6,0,5,0,4,0,8,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146945 : Forces 13 101 11 [1,6,0,5,0,4,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146946 : Forces 13 101 11 [1,6,10,5,0,4,0,8,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step146947 : Forces 13 101 11 [1,6,0,5,10,4,0,8,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146948 : Forces 13 101 11 [1,6,0,5,0,4,10,8,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step146949 : Forces 13 101 11 [1,6,0,5,0,4,0,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85692 : Forces 13 101 10 [1,6,0,5,0,4,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146946⟩, True.intro⟩, step146947⟩, True.intro⟩, step146948⟩, True.intro⟩, step146949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41393 : Forces 13 101 9 [1,6,0,5,0,4,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85688⟩, True.intro⟩, step85689⟩, True.intro⟩, step85690⟩, True.intro⟩, step85691⟩, True.intro⟩, step85692⟩, True.intro⟩
  decide +kernel

theorem step41394 : Forces 13 101 9 [1,6,0,5,0,4,0,0,8,3,0,2] [] Required := by
  refine priced 10001 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d255120e61e314824418820c2),(312,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step85693 : Forces 13 101 10 [1,6,0,5,0,4,0,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85694 : Forces 13 101 10 [1,6,9,5,0,4,0,0,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x195511ce61a3148),(2,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step85695 : Forces 13 101 10 [1,6,0,5,9,4,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step85696 : Forces 13 101 10 [1,6,0,5,0,4,9,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step318424 : Forces 13 101 13 [1,6,0,5,0,4,0,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318425 : Forces 13 101 13 [1,6,12,5,0,4,0,9,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424196 : Forces 13 101 15 [1,6,0,5,12,4,0,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424197 : Forces 13 101 15 [1,6,14,5,12,4,0,9,0,3,8,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step441289 : Forces 13 101 16 [1,6,0,5,12,4,14,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441290 : Forces 13 101 16 [1,6,15,5,12,4,14,9,0,3,8,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step441291 : Forces 13 101 16 [1,6,0,5,12,4,14,9,15,3,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step424198 : Forces 13 101 15 [1,6,0,5,12,4,14,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424199 : Forces 13 101 15 [1,6,0,5,12,4,0,9,14,3,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387445 : Forces 13 101 14 [1,6,0,5,12,4,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424198⟩, True.intro⟩, step424199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318426 : Forces 13 101 13 [1,6,0,5,12,4,0,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387445
  decide +kernel

theorem step424200 : Forces 13 101 15 [1,6,0,5,0,4,12,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424201 : Forces 13 101 15 [1,6,14,5,0,4,12,9,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441292 : Forces 13 101 16 [1,6,0,5,14,4,12,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441293 : Forces 13 101 16 [1,6,15,5,14,4,12,9,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step441294 : Forces 13 101 16 [1,6,0,5,14,4,12,9,15,3,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step424202 : Forces 13 101 15 [1,6,0,5,14,4,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424203 : Forces 13 101 15 [1,6,0,5,0,4,12,9,14,3,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step387446 : Forces 13 101 14 [1,6,0,5,0,4,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424201⟩, True.intro⟩, step424202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318427 : Forces 13 101 13 [1,6,0,5,0,4,12,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387446
  decide +kernel

theorem step318428 : Forces 13 101 13 [1,6,0,5,0,4,0,9,12,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step225172 : Forces 13 101 12 [1,6,0,5,0,4,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318425⟩, True.intro⟩, step318426⟩, True.intro⟩, step318427⟩, True.intro⟩, step318428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146950 : Forces 13 101 11 [1,6,0,5,0,4,0,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225172
  decide +kernel

theorem step85697 : Forces 13 101 10 [1,6,0,5,0,4,0,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146950
  decide +kernel

theorem step85698 : Forces 13 101 10 [1,6,0,5,0,4,0,0,9,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x5d324e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step41395 : Forces 13 101 9 [1,6,0,5,0,4,0,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85694⟩, True.intro⟩, step85695⟩, True.intro⟩, step85696⟩, step85697⟩, step85698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18708 : Forces 13 101 8 [1,6,0,5,0,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41390⟩, True.intro⟩, step41391⟩, True.intro⟩, step41392⟩, step41393⟩, step41394⟩, True.intro⟩, step41395⟩, True.intro⟩
  decide +kernel

theorem step8620 : Forces 13 101 7 [1,6,0,5,0,4,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18708
  decide +kernel

theorem step8621 : Forces 13 101 7 [1,0,6,5,0,4,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(185,p 0xc98b51965930e622414820a31a3082),(906,p 0xc98b51955120e61e314818a3122082),(205,p 0x64c5a8baa890730d14a4122082),(83,p 0x19316a2a8a241cc14a5122082),(164,p 0xc98b51545120e60e1882),(83,p 0xc98b51345120e60e1882)] ?_
  decide +kernel

theorem step8622 : Forces 13 101 7 [1,0,0,5,6,4,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step18709 : Forces 13 101 8 [1,0,0,5,0,4,6,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step85699 : Forces 13 101 10 [1,7,0,5,0,4,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85700 : Forces 13 101 10 [1,7,9,5,0,4,6,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85701 : Forces 13 101 10 [1,7,0,5,9,4,6,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step225173 : Forces 13 101 12 [1,7,0,5,0,4,6,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225174 : Forces 13 101 12 [1,7,11,5,0,4,6,9,0,3,0,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step225175 : Forces 13 101 12 [1,7,0,5,11,4,6,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step225176 : Forces 13 101 12 [1,7,0,5,0,4,6,9,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step318429 : Forces 13 101 13 [1,7,0,5,0,4,6,9,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step318430 : Forces 13 101 13 [1,7,12,5,0,4,6,9,0,3,11,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step318431 : Forces 13 101 13 [1,7,0,5,12,4,6,9,0,3,11,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step318432 : Forces 13 101 13 [1,7,0,5,0,4,6,9,12,3,11,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step225177 : Forces 13 101 12 [1,7,0,5,0,4,6,9,0,3,11,2] [] Required := by
  refine splitGap ?_ step318429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318430⟩, True.intro⟩, step318431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146951 : Forces 13 101 11 [1,7,0,5,0,4,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step225173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225174⟩, True.intro⟩, step225175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225176⟩, True.intro⟩, step225177⟩, True.intro⟩
  decide +kernel

theorem step85702 : Forces 13 101 10 [1,7,0,5,0,4,6,9,0,3,0,2] [] Required := by
  refine advance 5 7 ?_ step146951
  decide +kernel

theorem step85703 : Forces 13 101 10 [1,7,0,5,0,4,6,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step85704 : Forces 13 101 10 [1,7,0,5,0,4,6,0,0,3,9,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step41396 : Forces 13 101 9 [1,7,0,5,0,4,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85700⟩, True.intro⟩, step85701⟩, True.intro⟩, True.intro⟩, step85702⟩, step85703⟩, True.intro⟩, step85704⟩, True.intro⟩
  decide +kernel

theorem step18710 : Forces 13 101 8 [1,7,0,5,0,4,6,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41396
  decide +kernel

theorem step18711 : Forces 13 101 8 [1,0,7,5,0,4,6,0,0,3,0,2] [] Required := by
  refine priced 10002 [(469,p 0x64c5a8cb2520e29062239481ca3162882),(104,p 0x64c5a8caa4a0e21061e394818a3122082),(417,p 0x3262d4653250710830f18a4122082),(104,p 0x3262d4653210710830f18a4122082),(312,p 0x3262d4551210710830d14a4122082),(313,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step18712 : Forces 13 101 8 [1,0,0,5,7,4,6,0,0,3,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step18713 : Forces 13 101 8 [1,0,0,5,0,4,6,7,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18714 : Forces 13 101 8 [1,0,0,5,0,4,6,0,7,3,0,2] [] Required := by
  refine collision 5 7 8 10 10 ?_
  decide +kernel

theorem step18715 : Forces 13 101 8 [1,0,0,5,0,4,6,0,0,3,7,2] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step8623 : Forces 13 101 7 [1,0,0,5,0,4,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18710⟩, step18711⟩, True.intro⟩, step18712⟩, True.intro⟩, True.intro⟩, step18713⟩, step18714⟩, True.intro⟩, step18715⟩, True.intro⟩
  decide +kernel

theorem step18716 : Forces 13 101 8 [1,0,0,5,0,4,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step85705 : Forces 13 101 10 [1,7,0,5,0,4,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85706 : Forces 13 101 10 [1,7,9,5,0,4,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85707 : Forces 13 101 10 [1,7,0,5,9,4,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step146952 : Forces 13 101 11 [1,7,0,5,0,4,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146953 : Forces 13 101 11 [1,7,10,5,0,4,9,6,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step146954 : Forces 13 101 11 [1,7,0,5,10,4,9,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step146955 : Forces 13 101 11 [1,7,0,5,0,4,9,6,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146956 : Forces 13 101 11 [1,7,0,5,0,4,9,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85708 : Forces 13 101 10 [1,7,0,5,0,4,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146953⟩, True.intro⟩, step146954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146955⟩, True.intro⟩, step146956⟩, True.intro⟩
  decide +kernel

theorem step85709 : Forces 13 101 10 [1,7,0,5,0,4,0,6,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146957 : Forces 13 101 11 [1,7,0,5,0,4,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146958 : Forces 13 101 11 [1,7,10,5,0,4,0,6,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step146959 : Forces 13 101 11 [1,7,0,5,10,4,0,6,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146960 : Forces 13 101 11 [1,7,0,5,0,4,10,6,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step146961 : Forces 13 101 11 [1,7,0,5,0,4,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85710 : Forces 13 101 10 [1,7,0,5,0,4,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146958⟩, True.intro⟩, step146959⟩, True.intro⟩, step146960⟩, True.intro⟩, step146961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41397 : Forces 13 101 9 [1,7,0,5,0,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85706⟩, True.intro⟩, step85707⟩, True.intro⟩, step85708⟩, True.intro⟩, step85709⟩, True.intro⟩, step85710⟩, True.intro⟩
  decide +kernel

theorem step18717 : Forces 13 101 8 [1,7,0,5,0,4,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41397
  decide +kernel

theorem step18718 : Forces 13 101 8 [1,0,7,5,0,4,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step18719 : Forces 13 101 8 [1,0,0,5,7,4,0,6,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18720 : Forces 13 101 8 [1,0,0,5,0,4,7,6,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18721 : Forces 13 101 8 [1,0,0,5,0,4,0,6,7,3,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step41398 : Forces 13 101 9 [1,0,0,5,0,4,0,6,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step41399 : Forces 13 101 9 [1,8,0,5,0,4,0,6,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41400 : Forces 13 101 9 [1,0,8,5,0,4,0,6,0,3,7,2] [] Required := by
  refine priced 9998 [(256,p 0xc98941528e622394818a3122082),(1026,p 0xc94941120e61e314818a3122082),(128,p 0x64a4a0890730d18a4122082),(769,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step41401 : Forces 13 101 9 [1,0,0,5,8,4,0,6,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step41402 : Forces 13 101 9 [1,0,0,5,0,4,8,6,0,3,7,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step41403 : Forces 13 101 9 [1,0,0,5,0,4,0,6,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step18722 : Forces 13 101 8 [1,0,0,5,0,4,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step41398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41399⟩, step41400⟩, True.intro⟩, step41401⟩, True.intro⟩, step41402⟩, True.intro⟩, step41403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8624 : Forces 13 101 7 [1,0,0,5,0,4,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18717⟩, step18718⟩, True.intro⟩, step18719⟩, True.intro⟩, step18720⟩, True.intro⟩, step18721⟩, True.intro⟩, step18722⟩, True.intro⟩
  decide +kernel

theorem step8625 : Forces 13 101 7 [1,0,0,5,0,4,0,0,6,3,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step18723 : Forces 13 101 8 [1,0,0,5,0,4,0,0,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step18724 : Forces 13 101 8 [1,7,0,5,0,4,0,0,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18725 : Forces 13 101 8 [1,0,7,5,0,4,0,0,0,3,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61a314818a3122082),(1666,p 0x89e39cc)] ?_
  decide +kernel

theorem step18726 : Forces 13 101 8 [1,0,0,5,7,4,0,0,0,3,6,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step18727 : Forces 13 101 8 [1,0,0,5,0,4,7,0,0,3,6,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step146962 : Forces 13 101 11 [1,0,0,5,0,4,0,7,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step146963 : Forces 13 101 11 [1,10,0,5,0,4,0,7,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step146964 : Forces 13 101 11 [1,0,10,5,0,4,0,7,0,3,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314814a3122082),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step146965 : Forces 13 101 11 [1,0,0,5,10,4,0,7,0,3,6,2] [] Required := by
  refine priced 10003 [(215,p 0xc98941320e610728839079a3082),(858,p 0xc98941320e61072883906922082),(43,p 0x3262504473986922082)] ?_
  decide +kernel

theorem step146966 : Forces 13 101 11 [1,0,0,5,0,4,10,7,0,3,6,2] [] Required := by
  refine priced 10004 [(870,p 0xc98940a49c4a4c4482906922082),(434,p 0x4a5234529048a1082),(1957,p 0x38a1082)] ?_
  decide +kernel

theorem step146967 : Forces 13 101 11 [1,0,0,5,0,4,0,7,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step85711 : Forces 13 101 10 [1,0,0,5,0,4,0,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step146962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step146963⟩, step146964⟩, True.intro⟩, step146965⟩, True.intro⟩, step146966⟩, True.intro⟩, step146967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41404 : Forces 13 101 9 [1,0,0,5,0,4,0,7,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85711
  decide +kernel

theorem step18728 : Forces 13 101 8 [1,0,0,5,0,4,0,7,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41404
  decide +kernel

theorem step18729 : Forces 13 101 8 [1,0,0,5,0,4,0,0,7,3,6,2] [] Required := by
  refine priced 10000 [(357,p 0xcaa49cc4472906922082),(119,p 0x9a641cc3c62904922082),(238,p 0x9a239cc3c629048e1882),(1429,p 0x9a239cc34529038e1882),(238,p 0x99e39cc34529038a1082)] ?_
  decide +kernel

theorem step8626 : Forces 13 101 7 [1,0,0,5,0,4,0,0,0,3,6,2] [] Required := by
  refine splitGap ?_ step18723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18724⟩, step18725⟩, True.intro⟩, step18726⟩, True.intro⟩, step18727⟩, step18728⟩, step18729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3275 : Forces 13 101 6 [1,0,0,5,0,4,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8620⟩, step8621⟩, True.intro⟩, step8622⟩, True.intro⟩, step8623⟩, step8624⟩, step8625⟩, True.intro⟩, step8626⟩, True.intro⟩
  decide +kernel

end Pure13L101
