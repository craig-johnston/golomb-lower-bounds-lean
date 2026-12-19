import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42267 : Forces 13 101 9 [1,0,0,4,0,0,0,7,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step149308 : Forces 13 101 11 [1,8,0,4,0,0,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step227682 : Forces 13 101 12 [1,8,10,4,0,0,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step227683 : Forces 13 101 12 [1,8,10,4,11,0,0,7,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step321051 : Forces 13 101 13 [1,8,10,4,0,11,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step321052 : Forces 13 101 13 [1,8,10,4,12,11,0,7,6,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step321053 : Forces 13 101 13 [1,8,10,4,0,11,12,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step321054 : Forces 13 101 13 [1,8,10,4,0,11,0,7,6,12,3,2] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step227684 : Forces 13 101 12 [1,8,10,4,0,11,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321052⟩, True.intro⟩, step321053⟩, True.intro⟩, True.intro⟩, step321054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227685 : Forces 13 101 12 [1,8,10,4,0,0,11,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step227686 : Forces 13 101 12 [1,8,10,4,0,0,0,7,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149309 : Forces 13 101 11 [1,8,10,4,0,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227683⟩, step227684⟩, step227685⟩, True.intro⟩, True.intro⟩, step227686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227687 : Forces 13 101 12 [1,8,0,4,10,0,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227688 : Forces 13 101 12 [1,8,11,4,10,0,0,7,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step321055 : Forces 13 101 13 [1,8,0,4,10,11,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321056 : Forces 13 101 13 [1,8,12,4,10,11,0,7,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step321057 : Forces 13 101 13 [1,8,0,4,10,11,12,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step321058 : Forces 13 101 13 [1,8,0,4,10,11,0,7,6,12,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step227689 : Forces 13 101 12 [1,8,0,4,10,11,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321057⟩, True.intro⟩, True.intro⟩, step321058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321059 : Forces 13 101 13 [1,8,0,4,10,0,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321060 : Forces 13 101 13 [1,8,12,4,10,0,11,7,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step321061 : Forces 13 101 13 [1,8,0,4,10,12,11,7,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step321062 : Forces 13 101 13 [1,8,0,4,10,0,11,7,6,12,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step227690 : Forces 13 101 12 [1,8,0,4,10,0,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321060⟩, True.intro⟩, True.intro⟩, step321061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227691 : Forces 13 101 12 [1,8,0,4,10,0,0,7,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149310 : Forces 13 101 11 [1,8,0,4,10,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227688⟩, True.intro⟩, True.intro⟩, step227689⟩, step227690⟩, True.intro⟩, True.intro⟩, step227691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227692 : Forces 13 101 12 [1,8,0,4,0,10,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step321063 : Forces 13 101 13 [1,8,11,4,0,10,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step321064 : Forces 13 101 13 [1,8,11,4,12,10,0,7,6,0,3,2] [] Required := by
  refine priced 9999 [(556,p 0xc98a48c520992730739439c8),(555,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step321065 : Forces 13 101 13 [1,8,11,4,0,10,12,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step321066 : Forces 13 101 13 [1,8,11,4,0,10,0,7,6,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227693 : Forces 13 101 12 [1,8,11,4,0,10,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321064⟩, True.intro⟩, step321065⟩, True.intro⟩, True.intro⟩, step321066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321067 : Forces 13 101 13 [1,8,0,4,11,10,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321068 : Forces 13 101 13 [1,8,12,4,11,10,0,7,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step321069 : Forces 13 101 13 [1,8,0,4,11,10,12,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step321070 : Forces 13 101 13 [1,8,0,4,11,10,0,7,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227694 : Forces 13 101 12 [1,8,0,4,11,10,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321069⟩, True.intro⟩, True.intro⟩, step321070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321071 : Forces 13 101 13 [1,8,0,4,0,10,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321072 : Forces 13 101 13 [1,8,12,4,0,10,11,7,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step425283 : Forces 13 101 15 [1,8,0,4,12,10,11,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425284 : Forces 13 101 15 [1,8,14,4,12,10,11,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step425285 : Forces 13 101 15 [1,8,0,4,12,10,11,7,6,14,3,2] [] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step388874 : Forces 13 101 14 [1,8,0,4,12,10,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step425283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321073 : Forces 13 101 13 [1,8,0,4,12,10,11,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step388874
  decide +kernel

theorem step321074 : Forces 13 101 13 [1,8,0,4,0,10,11,7,6,12,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step227695 : Forces 13 101 12 [1,8,0,4,0,10,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321072⟩, True.intro⟩, step321073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227696 : Forces 13 101 12 [1,8,0,4,0,10,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step149311 : Forces 13 101 11 [1,8,0,4,0,10,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227693⟩, True.intro⟩, step227694⟩, True.intro⟩, step227695⟩, True.intro⟩, True.intro⟩, step227696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227697 : Forces 13 101 12 [1,8,0,4,0,0,10,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227698 : Forces 13 101 12 [1,8,11,4,0,0,10,7,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step321075 : Forces 13 101 13 [1,8,0,4,11,0,10,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step425286 : Forces 13 101 15 [1,8,12,4,11,0,10,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step425287 : Forces 13 101 15 [1,8,12,4,11,14,10,7,6,0,3,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step425288 : Forces 13 101 15 [1,8,12,4,11,0,10,7,6,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step388875 : Forces 13 101 14 [1,8,12,4,11,0,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step425286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321076 : Forces 13 101 13 [1,8,12,4,11,0,10,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step388875
  decide +kernel

theorem step321077 : Forces 13 101 13 [1,8,0,4,11,12,10,7,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step321078 : Forces 13 101 13 [1,8,0,4,11,0,10,7,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227699 : Forces 13 101 12 [1,8,0,4,11,0,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321076⟩, True.intro⟩, True.intro⟩, step321077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321079 : Forces 13 101 13 [1,8,0,4,0,11,10,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321080 : Forces 13 101 13 [1,8,12,4,0,11,10,7,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step321081 : Forces 13 101 13 [1,8,0,4,12,11,10,7,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step321082 : Forces 13 101 13 [1,8,0,4,0,11,10,7,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227700 : Forces 13 101 12 [1,8,0,4,0,11,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321080⟩, True.intro⟩, step321081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227701 : Forces 13 101 12 [1,8,0,4,0,0,10,7,6,11,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step149312 : Forces 13 101 11 [1,8,0,4,0,0,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227698⟩, True.intro⟩, step227699⟩, step227700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149313 : Forces 13 101 11 [1,8,0,4,0,0,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step87457 : Forces 13 101 10 [1,8,0,4,0,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step149308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149309⟩, True.intro⟩, step149310⟩, step149311⟩, step149312⟩, True.intro⟩, True.intro⟩, step149313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42268 : Forces 13 101 9 [1,8,0,4,0,0,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87457
  decide +kernel

theorem step87458 : Forces 13 101 10 [1,0,8,4,0,0,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step87459 : Forces 13 101 10 [1,9,8,4,0,0,0,7,6,0,3,2] [] Required := by
  refine priced 10001 [(870,p 0x19314918a4134cf18a40c51852882942),(434,p 0x325a924d13452902946),(435,p 0x89a294a),(870,p 0x1e318c)] ?_
  decide +kernel

theorem step87460 : Forces 13 101 10 [1,0,8,4,9,0,0,7,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step87461 : Forces 13 101 10 [1,0,8,4,0,9,0,7,6,0,3,2] [] Required := by
  refine priced 50 [(4,p 0x19314918a41324e61e394818a3162882),(2,p 0x19314914a41324e61a314814a3122082),(3,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step149314 : Forces 13 101 11 [1,0,8,4,0,0,9,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149315 : Forces 13 101 11 [1,10,8,4,0,0,9,7,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step149316 : Forces 13 101 11 [1,0,8,4,10,0,9,7,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step149317 : Forces 13 101 11 [1,0,8,4,0,10,9,7,6,0,3,2] [] Required := by
  refine priced 9998 [(588,p 0x64c5246290294722394818a3162882),(588,p 0x32629229481e314814a3122082),(883,p 0xa1082)] ?_
  decide +kernel

theorem step149318 : Forces 13 101 11 [1,0,8,4,0,0,9,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step87462 : Forces 13 101 10 [1,0,8,4,0,0,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step149314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149315⟩, True.intro⟩, True.intro⟩, step149316⟩, step149317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87463 : Forces 13 101 10 [1,0,8,4,0,0,0,7,6,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42269 : Forces 13 101 9 [1,0,8,4,0,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step87458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87459⟩, True.intro⟩, True.intro⟩, step87460⟩, step87461⟩, step87462⟩, True.intro⟩, True.intro⟩, step87463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42270 : Forces 13 101 9 [1,0,0,4,8,0,0,7,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step87464 : Forces 13 101 10 [1,0,0,4,0,8,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step227702 : Forces 13 101 12 [1,9,0,4,0,8,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step321083 : Forces 13 101 13 [1,9,11,4,0,8,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step321084 : Forces 13 101 13 [1,9,11,4,12,8,0,7,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step321085 : Forces 13 101 13 [1,9,11,4,0,8,12,7,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step321086 : Forces 13 101 13 [1,9,11,4,0,8,0,7,6,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227703 : Forces 13 101 12 [1,9,11,4,0,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321084⟩, True.intro⟩, step321085⟩, True.intro⟩, True.intro⟩, step321086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227704 : Forces 13 101 12 [1,9,0,4,11,8,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step321087 : Forces 13 101 13 [1,9,0,4,0,8,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321088 : Forces 13 101 13 [1,9,12,4,0,8,11,7,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step321089 : Forces 13 101 13 [1,9,0,4,12,8,11,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step321090 : Forces 13 101 13 [1,9,0,4,0,8,11,7,6,12,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step227705 : Forces 13 101 12 [1,9,0,4,0,8,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321088⟩, True.intro⟩, step321089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227706 : Forces 13 101 12 [1,9,0,4,0,8,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step149319 : Forces 13 101 11 [1,9,0,4,0,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227703⟩, True.intro⟩, step227704⟩, True.intro⟩, step227705⟩, True.intro⟩, True.intro⟩, step227706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87465 : Forces 13 101 10 [1,9,0,4,0,8,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149319
  decide +kernel

theorem step87466 : Forces 13 101 10 [1,0,9,4,0,8,0,7,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step87467 : Forces 13 101 10 [1,0,0,4,9,8,0,7,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step149320 : Forces 13 101 11 [1,0,0,4,0,8,9,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step321091 : Forces 13 101 13 [1,10,0,4,0,8,9,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321092 : Forces 13 101 13 [1,10,12,4,0,8,9,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step321093 : Forces 13 101 13 [1,10,0,4,12,8,9,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step321094 : Forces 13 101 13 [1,10,0,4,0,8,9,7,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227707 : Forces 13 101 12 [1,10,0,4,0,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321092⟩, True.intro⟩, step321093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149321 : Forces 13 101 11 [1,10,0,4,0,8,9,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227707
  decide +kernel

theorem step227708 : Forces 13 101 12 [1,0,10,4,0,8,9,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227709 : Forces 13 101 12 [1,11,10,4,0,8,9,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step227710 : Forces 13 101 12 [1,0,10,4,11,8,9,7,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step227711 : Forces 13 101 12 [1,0,10,4,0,8,9,7,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149322 : Forces 13 101 11 [1,0,10,4,0,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227709⟩, True.intro⟩, True.intro⟩, step227710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149323 : Forces 13 101 11 [1,0,0,4,10,8,9,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 22 ?_
  decide +kernel

theorem step149324 : Forces 13 101 11 [1,0,0,4,0,8,9,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step87468 : Forces 13 101 10 [1,0,0,4,0,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step149320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149321⟩, step149322⟩, True.intro⟩, step149323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87469 : Forces 13 101 10 [1,0,0,4,0,8,0,7,6,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42271 : Forces 13 101 9 [1,0,0,4,0,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step87464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87465⟩, step87466⟩, True.intro⟩, step87467⟩, True.intro⟩, step87468⟩, True.intro⟩, True.intro⟩, step87469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87470 : Forces 13 101 10 [1,0,0,4,0,0,8,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step227712 : Forces 13 101 12 [1,9,0,4,0,0,8,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227713 : Forces 13 101 12 [1,9,11,4,0,0,8,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step227714 : Forces 13 101 12 [1,9,0,4,11,0,8,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step321095 : Forces 13 101 13 [1,9,0,4,0,11,8,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321096 : Forces 13 101 13 [1,9,12,4,0,11,8,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step321097 : Forces 13 101 13 [1,9,0,4,12,11,8,7,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step321098 : Forces 13 101 13 [1,9,0,4,0,11,8,7,6,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227715 : Forces 13 101 12 [1,9,0,4,0,11,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321096⟩, True.intro⟩, step321097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227716 : Forces 13 101 12 [1,9,0,4,0,0,8,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step149325 : Forces 13 101 11 [1,9,0,4,0,0,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227713⟩, True.intro⟩, step227714⟩, step227715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87471 : Forces 13 101 10 [1,9,0,4,0,0,8,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149325
  decide +kernel

theorem step87472 : Forces 13 101 10 [1,0,9,4,0,0,8,7,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step87473 : Forces 13 101 10 [1,0,0,4,9,0,8,7,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step149326 : Forces 13 101 11 [1,0,0,4,0,9,8,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step321099 : Forces 13 101 13 [1,10,0,4,0,9,8,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step425289 : Forces 13 101 15 [1,10,12,4,0,9,8,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step425290 : Forces 13 101 15 [1,10,12,4,14,9,8,7,6,0,3,2] [] Required := by
  refine collision 2 5 5 9 30 ?_
  decide +kernel

theorem step425291 : Forces 13 101 15 [1,10,12,4,0,9,8,7,6,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step388876 : Forces 13 101 14 [1,10,12,4,0,9,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step425289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321100 : Forces 13 101 13 [1,10,12,4,0,9,8,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step388876
  decide +kernel

theorem step321101 : Forces 13 101 13 [1,10,0,4,12,9,8,7,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step321102 : Forces 13 101 13 [1,10,0,4,0,9,8,7,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227717 : Forces 13 101 12 [1,10,0,4,0,9,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step321099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321100⟩, True.intro⟩, step321101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149327 : Forces 13 101 11 [1,10,0,4,0,9,8,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227717
  decide +kernel

theorem step227718 : Forces 13 101 12 [1,0,10,4,0,9,8,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227719 : Forces 13 101 12 [1,11,10,4,0,9,8,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step227720 : Forces 13 101 12 [1,0,10,4,11,9,8,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step227721 : Forces 13 101 12 [1,0,10,4,0,9,8,7,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149328 : Forces 13 101 11 [1,0,10,4,0,9,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step227718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227719⟩, True.intro⟩, True.intro⟩, step227720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149329 : Forces 13 101 11 [1,0,0,4,10,9,8,7,6,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0x19314918a40c51c69a3082),(123,p 0xc98a48c52069a3082),(247,p 0xc98a48c5206962882),(618,p 0x64c52458e1882)] ?_
  decide +kernel

theorem step149330 : Forces 13 101 11 [1,0,0,4,0,9,8,7,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87474 : Forces 13 101 10 [1,0,0,4,0,9,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step149326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149327⟩, step149328⟩, True.intro⟩, step149329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87475 : Forces 13 101 10 [1,0,0,4,0,0,8,7,6,9,3,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step42272 : Forces 13 101 9 [1,0,0,4,0,0,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step87470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87471⟩, step87472⟩, True.intro⟩, step87473⟩, step87474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42273 : Forces 13 101 9 [1,0,0,4,0,0,0,7,6,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19120 : Forces 13 101 8 [1,0,0,4,0,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step42267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42268⟩, step42269⟩, True.intro⟩, step42270⟩, step42271⟩, step42272⟩, True.intro⟩, True.intro⟩, step42273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19121 : Forces 13 101 8 [1,0,0,4,0,0,0,0,6,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x174d13c72905922082),(1,p 0x1344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
