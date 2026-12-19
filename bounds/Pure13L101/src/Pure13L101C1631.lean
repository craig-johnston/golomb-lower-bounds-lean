import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42693 : Forces 13 101 9 [1,0,0,7,0,4,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step150834 : Forces 13 101 11 [1,8,0,7,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step230393 : Forces 13 101 12 [1,8,10,7,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step230394 : Forces 13 101 12 [1,8,10,7,11,4,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step230395 : Forces 13 101 12 [1,8,10,7,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step230396 : Forces 13 101 12 [1,8,10,7,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step324436 : Forces 13 101 13 [1,8,10,7,0,4,0,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step324437 : Forces 13 101 13 [1,8,10,7,12,4,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step324438 : Forces 13 101 13 [1,8,10,7,0,4,12,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step324439 : Forces 13 101 13 [1,8,10,7,0,4,0,6,12,11,3,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step230397 : Forces 13 101 12 [1,8,10,7,0,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step324436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324437⟩, True.intro⟩, step324438⟩, True.intro⟩, step324439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150835 : Forces 13 101 11 [1,8,10,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230394⟩, True.intro⟩, step230395⟩, True.intro⟩, step230396⟩, step230397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230398 : Forces 13 101 12 [1,8,0,7,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step230399 : Forces 13 101 12 [1,8,11,7,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0992730839439c8),(476,p 0x1964c4a0990730839439c8),(477,p 0x65325282241cc)] ?_
  decide +kernel

theorem step230400 : Forces 13 101 12 [1,8,0,7,10,4,11,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step230401 : Forces 13 101 12 [1,8,0,7,10,4,0,6,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step230402 : Forces 13 101 12 [1,8,0,7,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150836 : Forces 13 101 11 [1,8,0,7,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230400⟩, True.intro⟩, step230401⟩, step230402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230403 : Forces 13 101 12 [1,8,0,7,0,4,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step230404 : Forces 13 101 12 [1,8,11,7,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step324440 : Forces 13 101 13 [1,8,0,7,11,4,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step324441 : Forces 13 101 13 [1,8,12,7,11,4,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step324442 : Forces 13 101 13 [1,8,0,7,11,4,10,6,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step324443 : Forces 13 101 13 [1,8,0,7,11,4,10,6,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230405 : Forces 13 101 12 [1,8,0,7,11,4,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324442⟩, step324443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324444 : Forces 13 101 13 [1,8,0,7,0,4,10,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324445 : Forces 13 101 13 [1,8,12,7,0,4,10,6,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step324446 : Forces 13 101 13 [1,8,0,7,12,4,10,6,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step324447 : Forces 13 101 13 [1,8,0,7,0,4,10,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230406 : Forces 13 101 12 [1,8,0,7,0,4,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324445⟩, True.intro⟩, step324446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230407 : Forces 13 101 12 [1,8,0,7,0,4,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150837 : Forces 13 101 11 [1,8,0,7,0,4,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230404⟩, True.intro⟩, step230405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230406⟩, step230407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230408 : Forces 13 101 12 [1,8,0,7,0,4,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324448 : Forces 13 101 13 [1,8,11,7,0,4,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324449 : Forces 13 101 13 [1,8,11,7,12,4,0,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324450 : Forces 13 101 13 [1,8,11,7,0,4,12,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324451 : Forces 13 101 13 [1,8,11,7,0,4,0,6,10,12,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step230409 : Forces 13 101 12 [1,8,11,7,0,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324449⟩, True.intro⟩, step324450⟩, True.intro⟩, True.intro⟩, step324451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324452 : Forces 13 101 13 [1,8,0,7,11,4,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324453 : Forces 13 101 13 [1,8,12,7,11,4,0,6,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324454 : Forces 13 101 13 [1,8,0,7,11,4,12,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324455 : Forces 13 101 13 [1,8,0,7,11,4,0,6,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230410 : Forces 13 101 12 [1,8,0,7,11,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324454⟩, True.intro⟩, True.intro⟩, step324455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324456 : Forces 13 101 13 [1,8,0,7,0,4,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324457 : Forces 13 101 13 [1,8,12,7,0,4,11,6,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step324458 : Forces 13 101 13 [1,8,0,7,12,4,11,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324459 : Forces 13 101 13 [1,8,0,7,0,4,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230411 : Forces 13 101 12 [1,8,0,7,0,4,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324457⟩, True.intro⟩, step324458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230412 : Forces 13 101 12 [1,8,0,7,0,4,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150838 : Forces 13 101 11 [1,8,0,7,0,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step230408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230409⟩, True.intro⟩, step230410⟩, True.intro⟩, step230411⟩, True.intro⟩, True.intro⟩, step230412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230413 : Forces 13 101 12 [1,8,0,7,0,4,0,6,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324460 : Forces 13 101 13 [1,8,11,7,0,4,0,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step324461 : Forces 13 101 13 [1,8,11,7,12,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step324462 : Forces 13 101 13 [1,8,11,7,0,4,12,6,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step324463 : Forces 13 101 13 [1,8,11,7,0,4,0,6,12,10,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step230414 : Forces 13 101 12 [1,8,11,7,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step324460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324461⟩, True.intro⟩, step324462⟩, True.intro⟩, step324463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230415 : Forces 13 101 12 [1,8,0,7,11,4,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step230416 : Forces 13 101 12 [1,8,0,7,0,4,11,6,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step230417 : Forces 13 101 12 [1,8,0,7,0,4,0,6,11,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150839 : Forces 13 101 11 [1,8,0,7,0,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step230413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230414⟩, True.intro⟩, step230415⟩, True.intro⟩, step230416⟩, True.intro⟩, step230417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88509 : Forces 13 101 10 [1,8,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150835⟩, True.intro⟩, step150836⟩, True.intro⟩, step150837⟩, True.intro⟩, step150838⟩, step150839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42694 : Forces 13 101 9 [1,8,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88509
  decide +kernel

theorem step88510 : Forces 13 101 10 [1,0,8,7,0,4,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step230418 : Forces 13 101 12 [1,9,8,7,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step230419 : Forces 13 101 12 [1,9,8,7,11,4,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step230420 : Forces 13 101 12 [1,9,8,7,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step230421 : Forces 13 101 12 [1,9,8,7,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step230422 : Forces 13 101 12 [1,9,8,7,0,4,0,6,0,11,3,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step150840 : Forces 13 101 11 [1,9,8,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230419⟩, True.intro⟩, step230420⟩, True.intro⟩, step230421⟩, step230422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88511 : Forces 13 101 10 [1,9,8,7,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150840
  decide +kernel

theorem step88512 : Forces 13 101 10 [1,0,8,7,9,4,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88513 : Forces 13 101 10 [1,0,8,7,0,4,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88514 : Forces 13 101 10 [1,0,8,7,0,4,0,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step150841 : Forces 13 101 11 [1,0,8,7,0,4,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150842 : Forces 13 101 11 [1,10,8,7,0,4,0,6,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step150843 : Forces 13 101 11 [1,0,8,7,10,4,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150844 : Forces 13 101 11 [1,0,8,7,0,4,10,6,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150845 : Forces 13 101 11 [1,0,8,7,0,4,0,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88515 : Forces 13 101 10 [1,0,8,7,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step150841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150842⟩, True.intro⟩, True.intro⟩, step150843⟩, True.intro⟩, step150844⟩, True.intro⟩, step150845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42695 : Forces 13 101 9 [1,0,8,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88511⟩, True.intro⟩, True.intro⟩, step88512⟩, True.intro⟩, step88513⟩, True.intro⟩, step88514⟩, step88515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88516 : Forces 13 101 10 [1,0,0,7,8,4,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e61072873905962882),(1,p 0x196494a099073073944922082),(1,p 0xca64a5044739838e1882)] ?_
  decide +kernel

theorem step230423 : Forces 13 101 12 [1,9,0,7,8,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step230424 : Forces 13 101 12 [1,9,11,7,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step230425 : Forces 13 101 12 [1,9,0,7,8,4,11,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step230426 : Forces 13 101 12 [1,9,0,7,8,4,0,6,11,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520992730839441c834518828c2),(357,p 0xc98a48c520992730839439c834518828c2),(357,p 0xc98a48c520992730839439c834418820c2),(358,p 0x5294)] ?_
  decide +kernel

theorem step391382 : Forces 13 101 14 [1,9,0,7,8,4,0,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step391383 : Forces 13 101 14 [1,9,13,7,8,4,0,6,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839439c8),(1,p 0x25291e39cc)] ?_
  decide +kernel

theorem step391384 : Forces 13 101 14 [1,9,0,7,8,4,13,6,0,11,3,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step391385 : Forces 13 101 14 [1,9,0,7,8,4,0,6,13,11,3,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step324464 : Forces 13 101 13 [1,9,0,7,8,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step391382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391384⟩, True.intro⟩, step391385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230427 : Forces 13 101 12 [1,9,0,7,8,4,0,6,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step324464
  decide +kernel

theorem step150846 : Forces 13 101 11 [1,9,0,7,8,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230425⟩, True.intro⟩, step230426⟩, step230427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88517 : Forces 13 101 10 [1,9,0,7,8,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150846
  decide +kernel

theorem step88518 : Forces 13 101 10 [1,0,9,7,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88519 : Forces 13 101 10 [1,0,0,7,8,4,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step88520 : Forces 13 101 10 [1,0,0,7,8,4,0,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step88521 : Forces 13 101 10 [1,0,0,7,8,4,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42696 : Forces 13 101 9 [1,0,0,7,8,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88517⟩, step88518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88519⟩, True.intro⟩, step88520⟩, step88521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88522 : Forces 13 101 10 [1,0,0,7,0,4,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step230428 : Forces 13 101 12 [1,9,0,7,0,4,8,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step230429 : Forces 13 101 12 [1,9,11,7,0,4,8,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step230430 : Forces 13 101 12 [1,9,0,7,11,4,8,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step391386 : Forces 13 101 14 [1,9,0,7,0,4,8,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391387 : Forces 13 101 14 [1,9,13,7,0,4,8,6,11,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step391388 : Forces 13 101 14 [1,9,0,7,13,4,8,6,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step391389 : Forces 13 101 14 [1,9,0,7,0,4,8,6,11,13,3,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step324465 : Forces 13 101 13 [1,9,0,7,0,4,8,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step391386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391387⟩, True.intro⟩, step391388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230431 : Forces 13 101 12 [1,9,0,7,0,4,8,6,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324465
  decide +kernel

theorem step230432 : Forces 13 101 12 [1,9,0,7,0,4,8,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step150847 : Forces 13 101 11 [1,9,0,7,0,4,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230429⟩, True.intro⟩, step230430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230431⟩, step230432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88523 : Forces 13 101 10 [1,9,0,7,0,4,8,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150847
  decide +kernel

theorem step150848 : Forces 13 101 11 [1,0,9,7,0,4,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step391390 : Forces 13 101 14 [1,10,9,7,0,4,8,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step391391 : Forces 13 101 14 [1,10,9,7,13,4,8,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step391392 : Forces 13 101 14 [1,10,9,7,0,4,8,6,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step391393 : Forces 13 101 14 [1,10,9,7,0,4,8,6,0,13,3,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step324466 : Forces 13 101 13 [1,10,9,7,0,4,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step391390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391392⟩, step391393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230433 : Forces 13 101 12 [1,10,9,7,0,4,8,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324466
  decide +kernel

theorem step150849 : Forces 13 101 11 [1,10,9,7,0,4,8,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230433
  decide +kernel

theorem step150850 : Forces 13 101 11 [1,0,9,7,10,4,8,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step150851 : Forces 13 101 11 [1,0,9,7,0,4,8,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step150852 : Forces 13 101 11 [1,0,9,7,0,4,8,6,0,10,3,2] [] Required := by
  refine priced 10007 [(455,p 0x64c4a0624e312622414820a31a3082),(2727,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step88524 : Forces 13 101 10 [1,0,9,7,0,4,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150849⟩, True.intro⟩, True.intro⟩, step150850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150851⟩, step150852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88525 : Forces 13 101 10 [1,0,0,7,9,4,8,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step88526 : Forces 13 101 10 [1,0,0,7,0,4,8,6,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88527 : Forces 13 101 10 [1,0,0,7,0,4,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42697 : Forces 13 101 9 [1,0,0,7,0,4,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88523⟩, step88524⟩, True.intro⟩, step88525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88526⟩, step88527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88528 : Forces 13 101 10 [1,0,0,7,0,4,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step230434 : Forces 13 101 12 [1,9,0,7,0,4,0,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324467 : Forces 13 101 13 [1,9,11,7,0,4,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324468 : Forces 13 101 13 [1,9,11,7,12,4,0,6,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324469 : Forces 13 101 13 [1,9,11,7,0,4,12,6,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step324470 : Forces 13 101 13 [1,9,11,7,0,4,0,6,8,12,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step230435 : Forces 13 101 12 [1,9,11,7,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324468⟩, True.intro⟩, step324469⟩, True.intro⟩, True.intro⟩, step324470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230436 : Forces 13 101 12 [1,9,0,7,11,4,0,6,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step324471 : Forces 13 101 13 [1,9,0,7,0,4,11,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324472 : Forces 13 101 13 [1,9,12,7,0,4,11,6,8,0,3,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step324473 : Forces 13 101 13 [1,9,0,7,12,4,11,6,8,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step324474 : Forces 13 101 13 [1,9,0,7,0,4,11,6,8,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230437 : Forces 13 101 12 [1,9,0,7,0,4,11,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324472⟩, True.intro⟩, step324473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230438 : Forces 13 101 12 [1,9,0,7,0,4,0,6,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step150853 : Forces 13 101 11 [1,9,0,7,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step230434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230435⟩, True.intro⟩, step230436⟩, True.intro⟩, step230437⟩, True.intro⟩, True.intro⟩, step230438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88529 : Forces 13 101 10 [1,9,0,7,0,4,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150853
  decide +kernel

theorem step150854 : Forces 13 101 11 [1,0,9,7,0,4,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324475 : Forces 13 101 13 [1,10,9,7,0,4,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324476 : Forces 13 101 13 [1,10,9,7,12,4,0,6,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step324477 : Forces 13 101 13 [1,10,9,7,0,4,12,6,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step324478 : Forces 13 101 13 [1,10,9,7,0,4,0,6,8,12,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step230439 : Forces 13 101 12 [1,10,9,7,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324476⟩, True.intro⟩, step324477⟩, True.intro⟩, True.intro⟩, step324478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150855 : Forces 13 101 11 [1,10,9,7,0,4,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230439
  decide +kernel

theorem step150856 : Forces 13 101 11 [1,0,9,7,10,4,0,6,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step150857 : Forces 13 101 11 [1,0,9,7,0,4,10,6,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step150858 : Forces 13 101 11 [1,0,9,7,0,4,0,6,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88530 : Forces 13 101 10 [1,0,9,7,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step150854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150855⟩, True.intro⟩, True.intro⟩, step150856⟩, True.intro⟩, step150857⟩, True.intro⟩, True.intro⟩, step150858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88531 : Forces 13 101 10 [1,0,0,7,9,4,0,6,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88532 : Forces 13 101 10 [1,0,0,7,0,4,9,6,8,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88533 : Forces 13 101 10 [1,0,0,7,0,4,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42698 : Forces 13 101 9 [1,0,0,7,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step88528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88529⟩, step88530⟩, True.intro⟩, step88531⟩, True.intro⟩, step88532⟩, True.intro⟩, True.intro⟩, step88533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88534 : Forces 13 101 10 [1,0,0,7,0,4,0,6,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step324479 : Forces 13 101 13 [1,9,0,7,0,4,0,6,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426638 : Forces 13 101 15 [1,9,12,7,0,4,0,6,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426639 : Forces 13 101 15 [1,9,12,7,14,4,0,6,0,8,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step442352 : Forces 13 101 16 [1,9,12,7,0,4,14,6,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442353 : Forces 13 101 16 [1,9,12,7,15,4,14,6,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step442354 : Forces 13 101 16 [1,9,12,7,0,4,14,6,15,8,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step426640 : Forces 13 101 15 [1,9,12,7,0,4,14,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step442352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426641 : Forces 13 101 15 [1,9,12,7,0,4,0,6,14,8,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step391394 : Forces 13 101 14 [1,9,12,7,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step426638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426639⟩, True.intro⟩, step426640⟩, True.intro⟩, step426641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324480 : Forces 13 101 13 [1,9,12,7,0,4,0,6,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step391394
  decide +kernel

theorem step426642 : Forces 13 101 15 [1,9,0,7,12,4,0,6,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step426643 : Forces 13 101 15 [1,9,14,7,12,4,0,6,0,8,3,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step442355 : Forces 13 101 16 [1,9,0,7,12,4,14,6,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442356 : Forces 13 101 16 [1,9,15,7,12,4,14,6,0,8,3,2] [] Required := by
  refine collision 1 3 5 8 24 ?_
  decide +kernel

theorem step442357 : Forces 13 101 16 [1,9,0,7,12,4,14,6,15,8,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step426644 : Forces 13 101 15 [1,9,0,7,12,4,14,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step442355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442358 : Forces 13 101 16 [1,9,0,7,12,4,0,6,14,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step442359 : Forces 13 101 16 [1,9,15,7,12,4,0,6,14,8,3,2] [] Required := by
  refine collision 0 3 8 11 25 ?_
  decide +kernel

theorem step442360 : Forces 13 101 16 [1,9,0,7,12,4,15,6,14,8,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step426645 : Forces 13 101 15 [1,9,0,7,12,4,0,6,14,8,3,2] [] Required := by
  refine splitGap ?_ step442358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391395 : Forces 13 101 14 [1,9,0,7,12,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step426642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426644⟩, True.intro⟩, step426645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324481 : Forces 13 101 13 [1,9,0,7,12,4,0,6,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step391395
  decide +kernel

theorem step426646 : Forces 13 101 15 [1,9,0,7,0,4,12,6,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step442361 : Forces 13 101 16 [1,9,14,7,0,4,12,6,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442362 : Forces 13 101 16 [1,9,14,7,15,4,12,6,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step442363 : Forces 13 101 16 [1,9,14,7,0,4,12,6,15,8,3,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step426647 : Forces 13 101 15 [1,9,14,7,0,4,12,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step442361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426648 : Forces 13 101 15 [1,9,0,7,14,4,12,6,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step426649 : Forces 13 101 15 [1,9,0,7,0,4,12,6,14,8,3,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step391396 : Forces 13 101 14 [1,9,0,7,0,4,12,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step426646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426647⟩, True.intro⟩, step426648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324482 : Forces 13 101 13 [1,9,0,7,0,4,12,6,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step391396
  decide +kernel

theorem step324483 : Forces 13 101 13 [1,9,0,7,0,4,0,6,12,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step230440 : Forces 13 101 12 [1,9,0,7,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step324479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324480⟩, True.intro⟩, step324481⟩, True.intro⟩, step324482⟩, True.intro⟩, step324483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150859 : Forces 13 101 11 [1,9,0,7,0,4,0,6,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step230440
  decide +kernel

theorem step88535 : Forces 13 101 10 [1,9,0,7,0,4,0,6,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step150859
  decide +kernel

theorem step150860 : Forces 13 101 11 [1,0,9,7,0,4,0,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150861 : Forces 13 101 11 [1,10,9,7,0,4,0,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step150862 : Forces 13 101 11 [1,0,9,7,10,4,0,6,0,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step150863 : Forces 13 101 11 [1,0,9,7,0,4,10,6,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step150864 : Forces 13 101 11 [1,0,9,7,0,4,0,6,10,8,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step88536 : Forces 13 101 10 [1,0,9,7,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step150860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150861⟩, True.intro⟩, True.intro⟩, step150862⟩, True.intro⟩, step150863⟩, True.intro⟩, step150864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88537 : Forces 13 101 10 [1,0,0,7,9,4,0,6,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step88538 : Forces 13 101 10 [1,0,0,7,0,4,9,6,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step88539 : Forces 13 101 10 [1,0,0,7,0,4,0,6,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42699 : Forces 13 101 9 [1,0,0,7,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step88534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88535⟩, step88536⟩, True.intro⟩, step88537⟩, True.intro⟩, step88538⟩, True.intro⟩, step88539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19223 : Forces 13 101 8 [1,0,0,7,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42694⟩, step42695⟩, True.intro⟩, step42696⟩, True.intro⟩, step42697⟩, True.intro⟩, step42698⟩, step42699⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
