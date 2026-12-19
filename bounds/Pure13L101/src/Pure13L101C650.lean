import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30531 : Forces 13 101 9 [1,0,0,4,0,6,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step119168 : Forces 13 101 11 [1,8,0,4,0,6,0,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189465 : Forces 13 101 12 [1,8,10,4,0,6,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step189466 : Forces 13 101 12 [1,8,10,4,11,6,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step189467 : Forces 13 101 12 [1,8,10,4,0,6,11,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step189468 : Forces 13 101 12 [1,8,10,4,0,6,0,7,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step189469 : Forces 13 101 12 [1,8,10,4,0,6,0,7,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step119169 : Forces 13 101 11 [1,8,10,4,0,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step189465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189466⟩, True.intro⟩, step189467⟩, True.intro⟩, step189468⟩, step189469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189470 : Forces 13 101 12 [1,8,0,4,10,6,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189471 : Forces 13 101 12 [1,8,11,4,10,6,0,7,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step189472 : Forces 13 101 12 [1,8,0,4,10,6,11,7,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step189473 : Forces 13 101 12 [1,8,0,4,10,6,0,7,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2)] ?_
  decide +kernel

theorem step189474 : Forces 13 101 12 [1,8,0,4,10,6,0,7,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step119170 : Forces 13 101 11 [1,8,0,4,10,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step189470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189472⟩, True.intro⟩, step189473⟩, step189474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189475 : Forces 13 101 12 [1,8,0,4,0,6,10,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189476 : Forces 13 101 12 [1,8,11,4,0,6,10,7,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step189477 : Forces 13 101 12 [1,8,0,4,11,6,10,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step277117 : Forces 13 101 13 [1,8,0,4,0,6,10,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277118 : Forces 13 101 13 [1,8,12,4,0,6,10,7,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277119 : Forces 13 101 13 [1,8,0,4,12,6,10,7,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step277120 : Forces 13 101 13 [1,8,0,4,0,6,10,7,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189478 : Forces 13 101 12 [1,8,0,4,0,6,10,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step277117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277118⟩, True.intro⟩, step277119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189479 : Forces 13 101 12 [1,8,0,4,0,6,10,7,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119171 : Forces 13 101 11 [1,8,0,4,0,6,10,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step189475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189476⟩, True.intro⟩, step189477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189478⟩, step189479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189480 : Forces 13 101 12 [1,8,0,4,0,6,0,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277121 : Forces 13 101 13 [1,8,11,4,0,6,0,7,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277122 : Forces 13 101 13 [1,8,11,4,12,6,0,7,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step277123 : Forces 13 101 13 [1,8,11,4,0,6,12,7,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step277124 : Forces 13 101 13 [1,8,11,4,0,6,0,7,10,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189481 : Forces 13 101 12 [1,8,11,4,0,6,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step277121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277122⟩, True.intro⟩, step277123⟩, True.intro⟩, True.intro⟩, step277124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189482 : Forces 13 101 12 [1,8,0,4,11,6,0,7,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step189483 : Forces 13 101 12 [1,8,0,4,0,6,11,7,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189484 : Forces 13 101 12 [1,8,0,4,0,6,0,7,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119172 : Forces 13 101 11 [1,8,0,4,0,6,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step189480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189481⟩, True.intro⟩, step189482⟩, True.intro⟩, step189483⟩, True.intro⟩, True.intro⟩, step189484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189485 : Forces 13 101 12 [1,8,0,4,0,6,0,7,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189486 : Forces 13 101 12 [1,8,11,4,0,6,0,7,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189487 : Forces 13 101 12 [1,8,0,4,11,6,0,7,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step362061 : Forces 13 101 14 [1,8,0,4,0,6,11,7,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362062 : Forces 13 101 14 [1,8,13,4,0,6,11,7,0,10,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step362063 : Forces 13 101 14 [1,8,0,4,13,6,11,7,0,10,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step362064 : Forces 13 101 14 [1,8,0,4,0,6,11,7,13,10,2,3] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step277125 : Forces 13 101 13 [1,8,0,4,0,6,11,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step362061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362062⟩, True.intro⟩, step362063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189488 : Forces 13 101 12 [1,8,0,4,0,6,11,7,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277125
  decide +kernel

theorem step189489 : Forces 13 101 12 [1,8,0,4,0,6,0,7,11,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119173 : Forces 13 101 11 [1,8,0,4,0,6,0,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step189485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189486⟩, True.intro⟩, step189487⟩, True.intro⟩, step189488⟩, True.intro⟩, step189489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64686 : Forces 13 101 10 [1,8,0,4,0,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119169⟩, True.intro⟩, step119170⟩, True.intro⟩, step119171⟩, True.intro⟩, step119172⟩, step119173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30532 : Forces 13 101 9 [1,8,0,4,0,6,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64686
  decide +kernel

theorem step64687 : Forces 13 101 10 [1,0,8,4,0,6,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64688 : Forces 13 101 10 [1,9,8,4,0,6,0,7,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x65725282641cc3462902946)] ?_
  decide +kernel

theorem step64689 : Forces 13 101 10 [1,0,8,4,9,6,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step119174 : Forces 13 101 11 [1,0,8,4,0,6,9,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119175 : Forces 13 101 11 [1,10,8,4,0,6,9,7,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step119176 : Forces 13 101 11 [1,0,8,4,10,6,9,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step119177 : Forces 13 101 11 [1,0,8,4,0,6,9,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119178 : Forces 13 101 11 [1,0,8,4,0,6,9,7,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64690 : Forces 13 101 10 [1,0,8,4,0,6,9,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119175⟩, True.intro⟩, True.intro⟩, step119176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119177⟩, step119178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64691 : Forces 13 101 10 [1,0,8,4,0,6,0,7,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x19314914a41324e61e314818a3122082),(834,p 0xc96a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step119179 : Forces 13 101 11 [1,0,8,4,0,6,0,7,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step119180 : Forces 13 101 11 [1,10,8,4,0,6,0,7,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119181 : Forces 13 101 11 [1,0,8,4,10,6,0,7,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step362065 : Forces 13 101 14 [1,0,8,4,0,6,10,7,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step362066 : Forces 13 101 14 [1,13,8,4,0,6,10,7,0,9,2,3] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step362067 : Forces 13 101 14 [1,0,8,4,13,6,10,7,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step362068 : Forces 13 101 14 [1,0,8,4,0,6,10,7,13,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step277126 : Forces 13 101 13 [1,0,8,4,0,6,10,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step362065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step362066⟩, True.intro⟩, True.intro⟩, step362067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189490 : Forces 13 101 12 [1,0,8,4,0,6,10,7,0,9,2,3] [] Required := by
  refine advance 2 4 ?_ step277126
  decide +kernel

theorem step119182 : Forces 13 101 11 [1,0,8,4,0,6,10,7,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189490
  decide +kernel

theorem step119183 : Forces 13 101 11 [1,0,8,4,0,6,0,7,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step64692 : Forces 13 101 10 [1,0,8,4,0,6,0,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step119179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119180⟩, True.intro⟩, True.intro⟩, step119181⟩, True.intro⟩, step119182⟩, True.intro⟩, step119183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30533 : Forces 13 101 9 [1,0,8,4,0,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64688⟩, True.intro⟩, True.intro⟩, step64689⟩, True.intro⟩, step64690⟩, True.intro⟩, step64691⟩, step64692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30534 : Forces 13 101 9 [1,0,0,4,8,6,0,7,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step64693 : Forces 13 101 10 [1,0,0,4,0,6,8,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step189491 : Forces 13 101 12 [1,9,0,4,0,6,8,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189492 : Forces 13 101 12 [1,9,11,4,0,6,8,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step189493 : Forces 13 101 12 [1,9,0,4,11,6,8,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277127 : Forces 13 101 13 [1,9,0,4,0,6,8,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277128 : Forces 13 101 13 [1,9,12,4,0,6,8,7,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step277129 : Forces 13 101 13 [1,9,0,4,12,6,8,7,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step277130 : Forces 13 101 13 [1,9,0,4,0,6,8,7,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step189494 : Forces 13 101 12 [1,9,0,4,0,6,8,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step277127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277128⟩, True.intro⟩, step277129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277131 : Forces 13 101 13 [1,9,0,4,0,6,8,7,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step277132 : Forces 13 101 13 [1,9,12,4,0,6,8,7,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277133 : Forces 13 101 13 [1,9,0,4,12,6,8,7,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277134 : Forces 13 101 13 [1,9,0,4,0,6,8,7,12,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x22394834418820c2),(1,p 0x529418c6),(1,p 0x18c6)] ?_
  decide +kernel

theorem step189495 : Forces 13 101 12 [1,9,0,4,0,6,8,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step277131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277132⟩, True.intro⟩, step277133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119184 : Forces 13 101 11 [1,9,0,4,0,6,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step189491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189492⟩, True.intro⟩, step189493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189494⟩, step189495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64694 : Forces 13 101 10 [1,9,0,4,0,6,8,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119184
  decide +kernel

theorem step119185 : Forces 13 101 11 [1,0,9,4,0,6,8,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119186 : Forces 13 101 11 [1,10,9,4,0,6,8,7,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x65325281a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step119187 : Forces 13 101 11 [1,0,9,4,10,6,8,7,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step119188 : Forces 13 101 11 [1,0,9,4,0,6,8,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119189 : Forces 13 101 11 [1,0,9,4,0,6,8,7,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64695 : Forces 13 101 10 [1,0,9,4,0,6,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119186⟩, True.intro⟩, True.intro⟩, step119187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119188⟩, step119189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64696 : Forces 13 101 10 [1,0,0,4,9,6,8,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step64697 : Forces 13 101 10 [1,0,0,4,0,6,8,7,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64698 : Forces 13 101 10 [1,0,0,4,0,6,8,7,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30535 : Forces 13 101 9 [1,0,0,4,0,6,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64694⟩, step64695⟩, True.intro⟩, step64696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64697⟩, step64698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64699 : Forces 13 101 10 [1,0,0,4,0,6,0,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step189496 : Forces 13 101 12 [1,9,0,4,0,6,0,7,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189497 : Forces 13 101 12 [1,9,11,4,0,6,0,7,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189498 : Forces 13 101 12 [1,9,0,4,11,6,0,7,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277135 : Forces 13 101 13 [1,9,0,4,0,6,11,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277136 : Forces 13 101 13 [1,9,12,4,0,6,11,7,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step277137 : Forces 13 101 13 [1,9,0,4,12,6,11,7,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step277138 : Forces 13 101 13 [1,9,0,4,0,6,11,7,8,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189499 : Forces 13 101 12 [1,9,0,4,0,6,11,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step277135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277136⟩, True.intro⟩, step277137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189500 : Forces 13 101 12 [1,9,0,4,0,6,0,7,8,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119190 : Forces 13 101 11 [1,9,0,4,0,6,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step189496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189497⟩, True.intro⟩, step189498⟩, True.intro⟩, step189499⟩, True.intro⟩, True.intro⟩, step189500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64700 : Forces 13 101 10 [1,9,0,4,0,6,0,7,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119190
  decide +kernel

theorem step64701 : Forces 13 101 10 [1,0,9,4,0,6,0,7,8,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e622394818a3162882),(2,p 0x19314916a41324e61e314818a3122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step64702 : Forces 13 101 10 [1,0,0,4,9,6,0,7,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step64703 : Forces 13 101 10 [1,0,0,4,0,6,9,7,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64704 : Forces 13 101 10 [1,0,0,4,0,6,0,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30536 : Forces 13 101 9 [1,0,0,4,0,6,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step64699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64700⟩, step64701⟩, True.intro⟩, step64702⟩, True.intro⟩, step64703⟩, True.intro⟩, True.intro⟩, step64704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64705 : Forces 13 101 10 [1,0,0,4,0,6,0,7,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step64706 : Forces 13 101 10 [1,9,0,4,0,6,0,7,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step64707 : Forces 13 101 10 [1,0,9,4,0,6,0,7,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step64708 : Forces 13 101 10 [1,0,0,4,9,6,0,7,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step189501 : Forces 13 101 12 [1,0,0,4,0,6,9,7,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step410605 : Forces 13 101 15 [1,11,0,4,0,6,9,7,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410606 : Forces 13 101 15 [1,11,14,4,0,6,9,7,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step410607 : Forces 13 101 15 [1,11,0,4,14,6,9,7,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940a49c4a4c34418820c2),(2143,p 0x94a420c6)] ?_
  decide +kernel

theorem step410608 : Forces 13 101 15 [1,11,0,4,0,6,9,7,14,8,2,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step362069 : Forces 13 101 14 [1,11,0,4,0,6,9,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step410605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410606⟩, True.intro⟩, step410607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277139 : Forces 13 101 13 [1,11,0,4,0,6,9,7,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step362069
  decide +kernel

theorem step189502 : Forces 13 101 12 [1,11,0,4,0,6,9,7,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step277139
  decide +kernel

theorem step189503 : Forces 13 101 12 [1,0,11,4,0,6,9,7,0,8,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step189504 : Forces 13 101 12 [1,0,0,4,11,6,9,7,0,8,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step189505 : Forces 13 101 12 [1,0,0,4,0,6,9,7,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x4472905962882),(1,p 0x3c62904922082),(1,p 0x34529038e1882)] ?_
  decide +kernel

theorem step119191 : Forces 13 101 11 [1,0,0,4,0,6,9,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step189501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step189502⟩, step189503⟩, True.intro⟩, step189504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64709 : Forces 13 101 10 [1,0,0,4,0,6,9,7,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step119191
  decide +kernel

theorem step64710 : Forces 13 101 10 [1,0,0,4,0,6,0,7,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30537 : Forces 13 101 9 [1,0,0,4,0,6,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step64705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64706⟩, step64707⟩, True.intro⟩, step64708⟩, True.intro⟩, step64709⟩, True.intro⟩, step64710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14011 : Forces 13 101 8 [1,0,0,4,0,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30532⟩, step30533⟩, True.intro⟩, step30534⟩, True.intro⟩, step30535⟩, True.intro⟩, step30536⟩, step30537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30538 : Forces 13 101 9 [1,0,0,4,0,6,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step119192 : Forces 13 101 11 [1,8,0,4,0,6,0,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119193 : Forces 13 101 11 [1,8,10,4,0,6,0,0,7,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1931492e992730f1ca40c51852882942),(2,p 0x64c5249a641cc3462902946),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step189506 : Forces 13 101 12 [1,8,0,4,10,6,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189507 : Forces 13 101 12 [1,8,11,4,10,6,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step277140 : Forces 13 101 13 [1,8,0,4,10,6,11,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277141 : Forces 13 101 13 [1,8,12,4,10,6,11,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step362070 : Forces 13 101 14 [1,8,0,4,10,6,11,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362071 : Forces 13 101 14 [1,8,13,4,10,6,11,12,7,0,2,3] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step362072 : Forces 13 101 14 [1,8,0,4,10,6,11,12,7,13,2,3] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step277142 : Forces 13 101 13 [1,8,0,4,10,6,11,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step362070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277143 : Forces 13 101 13 [1,8,0,4,10,6,11,0,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189508 : Forces 13 101 12 [1,8,0,4,10,6,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step277140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277142⟩, True.intro⟩, step277143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277144 : Forces 13 101 13 [1,8,0,4,10,6,0,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277145 : Forces 13 101 13 [1,8,12,4,10,6,0,11,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step277146 : Forces 13 101 13 [1,8,0,4,10,6,12,11,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step277147 : Forces 13 101 13 [1,8,0,4,10,6,0,11,7,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189509 : Forces 13 101 12 [1,8,0,4,10,6,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step277144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277146⟩, True.intro⟩, True.intro⟩, step277147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189510 : Forces 13 101 12 [1,8,0,4,10,6,0,0,7,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step119194 : Forces 13 101 11 [1,8,0,4,10,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step189506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189508⟩, step189509⟩, True.intro⟩, step189510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189511 : Forces 13 101 12 [1,8,0,4,0,6,10,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277148 : Forces 13 101 13 [1,8,11,4,0,6,10,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277149 : Forces 13 101 13 [1,8,11,4,12,6,10,0,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277150 : Forces 13 101 13 [1,8,11,4,0,6,10,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step277151 : Forces 13 101 13 [1,8,11,4,0,6,10,0,7,12,2,3] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step189512 : Forces 13 101 12 [1,8,11,4,0,6,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step277148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277149⟩, True.intro⟩, True.intro⟩, step277150⟩, True.intro⟩, step277151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277152 : Forces 13 101 13 [1,8,0,4,11,6,10,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277153 : Forces 13 101 13 [1,8,12,4,11,6,10,0,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step362073 : Forces 13 101 14 [1,8,0,4,11,6,10,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362074 : Forces 13 101 14 [1,8,13,4,11,6,10,12,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step362075 : Forces 13 101 14 [1,8,0,4,11,6,10,12,7,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step277154 : Forces 13 101 13 [1,8,0,4,11,6,10,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step362073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277155 : Forces 13 101 13 [1,8,0,4,11,6,10,0,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189513 : Forces 13 101 12 [1,8,0,4,11,6,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step277152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277154⟩, True.intro⟩, step277155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277156 : Forces 13 101 13 [1,8,0,4,0,6,10,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277157 : Forces 13 101 13 [1,8,12,4,0,6,10,11,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step277158 : Forces 13 101 13 [1,8,0,4,12,6,10,11,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step277159 : Forces 13 101 13 [1,8,0,4,0,6,10,11,7,12,2,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step189514 : Forces 13 101 12 [1,8,0,4,0,6,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step277156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277157⟩, True.intro⟩, step277158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189515 : Forces 13 101 12 [1,8,0,4,0,6,10,0,7,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119195 : Forces 13 101 11 [1,8,0,4,0,6,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step189511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189512⟩, True.intro⟩, step189513⟩, True.intro⟩, True.intro⟩, step189514⟩, True.intro⟩, step189515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189516 : Forces 13 101 12 [1,8,0,4,0,6,0,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277160 : Forces 13 101 13 [1,8,11,4,0,6,0,10,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277161 : Forces 13 101 13 [1,8,11,4,12,6,0,10,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step362076 : Forces 13 101 14 [1,8,11,4,0,6,12,10,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step362077 : Forces 13 101 14 [1,8,11,4,13,6,12,10,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step362078 : Forces 13 101 14 [1,8,11,4,0,6,12,10,7,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277162 : Forces 13 101 13 [1,8,11,4,0,6,12,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step362076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277163 : Forces 13 101 13 [1,8,11,4,0,6,0,10,7,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189517 : Forces 13 101 12 [1,8,11,4,0,6,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step277160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277161⟩, True.intro⟩, step277162⟩, True.intro⟩, True.intro⟩, step277163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189518 : Forces 13 101 12 [1,8,0,4,11,6,0,10,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step189519 : Forces 13 101 12 [1,8,0,4,0,6,11,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189520 : Forces 13 101 12 [1,8,0,4,0,6,0,10,7,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119196 : Forces 13 101 11 [1,8,0,4,0,6,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step189516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189517⟩, True.intro⟩, step189518⟩, True.intro⟩, step189519⟩, True.intro⟩, True.intro⟩, step189520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119197 : Forces 13 101 11 [1,8,0,4,0,6,0,0,7,10,2,3] [] Required := by
  refine priced 16 [(2,p 0x5d320e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step64711 : Forces 13 101 10 [1,8,0,4,0,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119193⟩, True.intro⟩, step119194⟩, True.intro⟩, step119195⟩, step119196⟩, True.intro⟩, step119197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30539 : Forces 13 101 9 [1,8,0,4,0,6,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64711
  decide +kernel

theorem step30540 : Forces 13 101 9 [1,0,8,4,0,6,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step30541 : Forces 13 101 9 [1,0,0,4,8,6,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(968,p 0x32629265324e61072873906962882),(322,p 0xc94a4913c739838a1082),(645,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step30542 : Forces 13 101 9 [1,0,0,4,0,6,8,0,7,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step64712 : Forces 13 101 10 [1,0,0,4,0,6,0,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step189521 : Forces 13 101 12 [1,9,0,4,0,6,0,8,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189522 : Forces 13 101 12 [1,9,11,4,0,6,0,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189523 : Forces 13 101 12 [1,9,0,4,11,6,0,8,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277164 : Forces 13 101 13 [1,9,0,4,0,6,11,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277165 : Forces 13 101 13 [1,9,12,4,0,6,11,8,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step277166 : Forces 13 101 13 [1,9,0,4,12,6,11,8,7,0,2,3] [] Required := by
  refine priced 9998 [(282,p 0x19314918a40c51c628c44718838c2),(141,p 0x19314918a40c51c628c3c618830c2),(281,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step277167 : Forces 13 101 13 [1,9,0,4,0,6,11,8,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189524 : Forces 13 101 12 [1,9,0,4,0,6,11,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step277164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277165⟩, True.intro⟩, step277166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189525 : Forces 13 101 12 [1,9,0,4,0,6,0,8,7,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119198 : Forces 13 101 11 [1,9,0,4,0,6,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step189521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189522⟩, True.intro⟩, step189523⟩, True.intro⟩, step189524⟩, True.intro⟩, True.intro⟩, step189525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64713 : Forces 13 101 10 [1,9,0,4,0,6,0,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119198
  decide +kernel

theorem step64714 : Forces 13 101 10 [1,0,9,4,0,6,0,8,7,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e622394818a3162882),(2,p 0x19314916a41324e61e314818a3122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step64715 : Forces 13 101 10 [1,0,0,4,9,6,0,8,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step64716 : Forces 13 101 10 [1,0,0,4,0,6,9,8,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64717 : Forces 13 101 10 [1,0,0,4,0,6,0,8,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30543 : Forces 13 101 9 [1,0,0,4,0,6,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step64712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64713⟩, step64714⟩, True.intro⟩, step64715⟩, True.intro⟩, step64716⟩, True.intro⟩, True.intro⟩, step64717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30544 : Forces 13 101 9 [1,0,0,4,0,6,0,0,7,8,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14012 : Forces 13 101 8 [1,0,0,4,0,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30539⟩, step30540⟩, True.intro⟩, step30541⟩, True.intro⟩, step30542⟩, step30543⟩, True.intro⟩, step30544⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
