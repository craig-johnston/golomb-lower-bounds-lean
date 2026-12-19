import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31027 : Forces 13 101 9 [1,0,0,7,0,4,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step120671 : Forces 13 101 11 [1,8,0,7,0,4,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step192239 : Forces 13 101 12 [1,8,10,7,0,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step192240 : Forces 13 101 12 [1,8,10,7,11,4,0,6,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step192241 : Forces 13 101 12 [1,8,10,7,0,4,11,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step192242 : Forces 13 101 12 [1,8,10,7,0,4,0,6,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step192243 : Forces 13 101 12 [1,8,10,7,0,4,0,6,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step120672 : Forces 13 101 11 [1,8,10,7,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192240⟩, True.intro⟩, step192241⟩, True.intro⟩, step192242⟩, step192243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192244 : Forces 13 101 12 [1,8,0,7,10,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step192245 : Forces 13 101 12 [1,8,11,7,10,4,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step192246 : Forces 13 101 12 [1,8,0,7,10,4,11,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step192247 : Forces 13 101 12 [1,8,0,7,10,4,0,6,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step280407 : Forces 13 101 13 [1,8,0,7,10,4,0,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step280408 : Forces 13 101 13 [1,8,12,7,10,4,0,6,0,11,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step280409 : Forces 13 101 13 [1,8,0,7,10,4,12,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step435586 : Forces 13 101 16 [1,8,0,7,10,4,0,6,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435587 : Forces 13 101 16 [1,8,15,7,10,4,0,6,12,11,2,3] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step435588 : Forces 13 101 16 [1,8,0,7,10,4,15,6,12,11,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step411608 : Forces 13 101 15 [1,8,0,7,10,4,0,6,12,11,2,3] [] Required := by
  refine splitGap ?_ step435586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364033 : Forces 13 101 14 [1,8,0,7,10,4,0,6,12,11,2,3] [] Required := by
  refine advance 4 6 ?_ step411608
  decide +kernel

theorem step280410 : Forces 13 101 13 [1,8,0,7,10,4,0,6,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364033
  decide +kernel

theorem step192248 : Forces 13 101 12 [1,8,0,7,10,4,0,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step280407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280409⟩, True.intro⟩, step280410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120673 : Forces 13 101 11 [1,8,0,7,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192246⟩, True.intro⟩, step192247⟩, step192248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192249 : Forces 13 101 12 [1,8,0,7,0,4,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step192250 : Forces 13 101 12 [1,8,11,7,0,4,10,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step280411 : Forces 13 101 13 [1,8,0,7,11,4,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280412 : Forces 13 101 13 [1,8,12,7,11,4,10,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step280413 : Forces 13 101 13 [1,8,0,7,11,4,10,6,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step280414 : Forces 13 101 13 [1,8,0,7,11,4,10,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192251 : Forces 13 101 12 [1,8,0,7,11,4,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280413⟩, step280414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280415 : Forces 13 101 13 [1,8,0,7,0,4,10,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280416 : Forces 13 101 13 [1,8,12,7,0,4,10,6,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step280417 : Forces 13 101 13 [1,8,0,7,12,4,10,6,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step280418 : Forces 13 101 13 [1,8,0,7,0,4,10,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192252 : Forces 13 101 12 [1,8,0,7,0,4,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280416⟩, True.intro⟩, step280417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192253 : Forces 13 101 12 [1,8,0,7,0,4,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step120674 : Forces 13 101 11 [1,8,0,7,0,4,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192250⟩, True.intro⟩, step192251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192252⟩, step192253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192254 : Forces 13 101 12 [1,8,0,7,0,4,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280419 : Forces 13 101 13 [1,8,11,7,0,4,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280420 : Forces 13 101 13 [1,8,11,7,12,4,0,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280421 : Forces 13 101 13 [1,8,11,7,0,4,12,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280422 : Forces 13 101 13 [1,8,11,7,0,4,0,6,10,12,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step192255 : Forces 13 101 12 [1,8,11,7,0,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280420⟩, True.intro⟩, step280421⟩, True.intro⟩, True.intro⟩, step280422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280423 : Forces 13 101 13 [1,8,0,7,11,4,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280424 : Forces 13 101 13 [1,8,12,7,11,4,0,6,10,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step280425 : Forces 13 101 13 [1,8,0,7,11,4,12,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280426 : Forces 13 101 13 [1,8,0,7,11,4,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step192256 : Forces 13 101 12 [1,8,0,7,11,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280425⟩, True.intro⟩, True.intro⟩, step280426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280427 : Forces 13 101 13 [1,8,0,7,0,4,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280428 : Forces 13 101 13 [1,8,12,7,0,4,11,6,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step280429 : Forces 13 101 13 [1,8,0,7,12,4,11,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280430 : Forces 13 101 13 [1,8,0,7,0,4,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192257 : Forces 13 101 12 [1,8,0,7,0,4,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280428⟩, True.intro⟩, step280429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192258 : Forces 13 101 12 [1,8,0,7,0,4,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120675 : Forces 13 101 11 [1,8,0,7,0,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step192254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192255⟩, True.intro⟩, step192256⟩, True.intro⟩, step192257⟩, True.intro⟩, True.intro⟩, step192258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192259 : Forces 13 101 12 [1,8,0,7,0,4,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step364034 : Forces 13 101 14 [1,8,11,7,0,4,0,6,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step364035 : Forces 13 101 14 [1,8,11,7,13,4,0,6,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step364036 : Forces 13 101 14 [1,8,11,7,0,4,13,6,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step364037 : Forces 13 101 14 [1,8,11,7,0,4,0,6,13,10,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step280431 : Forces 13 101 13 [1,8,11,7,0,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step364034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364035⟩, True.intro⟩, step364036⟩, True.intro⟩, step364037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192260 : Forces 13 101 12 [1,8,11,7,0,4,0,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step280431
  decide +kernel

theorem step192261 : Forces 13 101 12 [1,8,0,7,11,4,0,6,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step192262 : Forces 13 101 12 [1,8,0,7,0,4,11,6,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step192263 : Forces 13 101 12 [1,8,0,7,0,4,0,6,11,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step120676 : Forces 13 101 11 [1,8,0,7,0,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step192259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192260⟩, True.intro⟩, step192261⟩, True.intro⟩, step192262⟩, True.intro⟩, step192263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65705 : Forces 13 101 10 [1,8,0,7,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120672⟩, True.intro⟩, step120673⟩, True.intro⟩, step120674⟩, True.intro⟩, step120675⟩, step120676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31028 : Forces 13 101 9 [1,8,0,7,0,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65705
  decide +kernel

theorem step65706 : Forces 13 101 10 [1,0,8,7,0,4,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step192264 : Forces 13 101 12 [1,9,8,7,0,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step192265 : Forces 13 101 12 [1,9,8,7,11,4,0,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step192266 : Forces 13 101 12 [1,9,8,7,0,4,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step192267 : Forces 13 101 12 [1,9,8,7,0,4,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step192268 : Forces 13 101 12 [1,9,8,7,0,4,0,6,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb92941120e61a2948)] ?_
  decide +kernel

theorem step120677 : Forces 13 101 11 [1,9,8,7,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192265⟩, True.intro⟩, step192266⟩, True.intro⟩, step192267⟩, step192268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65707 : Forces 13 101 10 [1,9,8,7,0,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120677
  decide +kernel

theorem step65708 : Forces 13 101 10 [1,0,8,7,9,4,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65709 : Forces 13 101 10 [1,0,8,7,0,4,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65710 : Forces 13 101 10 [1,0,8,7,0,4,0,6,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step120678 : Forces 13 101 11 [1,0,8,7,0,4,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step120679 : Forces 13 101 11 [1,10,8,7,0,4,0,6,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step120680 : Forces 13 101 11 [1,0,8,7,10,4,0,6,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120681 : Forces 13 101 11 [1,0,8,7,0,4,10,6,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120682 : Forces 13 101 11 [1,0,8,7,0,4,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step65711 : Forces 13 101 10 [1,0,8,7,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step120678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120679⟩, True.intro⟩, True.intro⟩, step120680⟩, True.intro⟩, step120681⟩, True.intro⟩, step120682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31029 : Forces 13 101 9 [1,0,8,7,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65707⟩, True.intro⟩, True.intro⟩, step65708⟩, True.intro⟩, step65709⟩, True.intro⟩, step65710⟩, step65711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31030 : Forces 13 101 9 [1,0,0,7,8,4,0,6,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step65712 : Forces 13 101 10 [1,0,0,7,0,4,8,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step192269 : Forces 13 101 12 [1,9,0,7,0,4,8,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step192270 : Forces 13 101 12 [1,9,11,7,0,4,8,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step192271 : Forces 13 101 12 [1,9,0,7,11,4,8,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step192272 : Forces 13 101 12 [1,9,0,7,0,4,8,6,11,0,2,3] [] Required := by
  refine priced 9997 [(238,p 0xc98a48c520628e314626494844618830c2),(714,p 0x32629231482239482c418820c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step192273 : Forces 13 101 12 [1,9,0,7,0,4,8,6,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x12948629418c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step120683 : Forces 13 101 11 [1,9,0,7,0,4,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192270⟩, True.intro⟩, step192271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192272⟩, step192273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65713 : Forces 13 101 10 [1,9,0,7,0,4,8,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120683
  decide +kernel

theorem step120684 : Forces 13 101 11 [1,0,9,7,0,4,8,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step364038 : Forces 13 101 14 [1,10,9,7,0,4,8,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step364039 : Forces 13 101 14 [1,10,9,7,13,4,8,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step364040 : Forces 13 101 14 [1,10,9,7,0,4,8,6,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step364041 : Forces 13 101 14 [1,10,9,7,0,4,8,6,0,13,2,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step280432 : Forces 13 101 13 [1,10,9,7,0,4,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step364038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364040⟩, step364041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192274 : Forces 13 101 12 [1,10,9,7,0,4,8,6,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step280432
  decide +kernel

theorem step120685 : Forces 13 101 11 [1,10,9,7,0,4,8,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step192274
  decide +kernel

theorem step120686 : Forces 13 101 11 [1,0,9,7,10,4,8,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step120687 : Forces 13 101 11 [1,0,9,7,0,4,8,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step120688 : Forces 13 101 11 [1,0,9,7,0,4,8,6,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65714 : Forces 13 101 10 [1,0,9,7,0,4,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120685⟩, True.intro⟩, True.intro⟩, step120686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120687⟩, step120688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65715 : Forces 13 101 10 [1,0,0,7,9,4,8,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step65716 : Forces 13 101 10 [1,0,0,7,0,4,8,6,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65717 : Forces 13 101 10 [1,0,0,7,0,4,8,6,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step31031 : Forces 13 101 9 [1,0,0,7,0,4,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65713⟩, step65714⟩, True.intro⟩, step65715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65716⟩, step65717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65718 : Forces 13 101 10 [1,0,0,7,0,4,0,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step192275 : Forces 13 101 12 [1,9,0,7,0,4,0,6,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280433 : Forces 13 101 13 [1,9,11,7,0,4,0,6,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280434 : Forces 13 101 13 [1,9,11,7,12,4,0,6,8,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step280435 : Forces 13 101 13 [1,9,11,7,0,4,12,6,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step280436 : Forces 13 101 13 [1,9,11,7,0,4,0,6,8,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step192276 : Forces 13 101 12 [1,9,11,7,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step280433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280434⟩, True.intro⟩, step280435⟩, True.intro⟩, True.intro⟩, step280436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192277 : Forces 13 101 12 [1,9,0,7,11,4,0,6,8,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730839439c834618830c2),(833,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step192278 : Forces 13 101 12 [1,9,0,7,0,4,11,6,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x326292314822394834418820c2)] ?_
  decide +kernel

theorem step192279 : Forces 13 101 12 [1,9,0,7,0,4,0,6,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step120689 : Forces 13 101 11 [1,9,0,7,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step192275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192276⟩, True.intro⟩, step192277⟩, True.intro⟩, step192278⟩, True.intro⟩, True.intro⟩, step192279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65719 : Forces 13 101 10 [1,9,0,7,0,4,0,6,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120689
  decide +kernel

theorem step65720 : Forces 13 101 10 [1,0,9,7,0,4,0,6,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394818a3122082)] ?_
  decide +kernel

theorem step65721 : Forces 13 101 10 [1,0,0,7,9,4,0,6,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step65722 : Forces 13 101 10 [1,0,0,7,0,4,9,6,8,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65723 : Forces 13 101 10 [1,0,0,7,0,4,0,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step31032 : Forces 13 101 9 [1,0,0,7,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step65718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65719⟩, step65720⟩, True.intro⟩, step65721⟩, True.intro⟩, step65722⟩, True.intro⟩, True.intro⟩, step65723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65724 : Forces 13 101 10 [1,0,0,7,0,4,0,6,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step65725 : Forces 13 101 10 [1,9,0,7,0,4,0,6,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step192280 : Forces 13 101 12 [1,0,9,7,0,4,0,6,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step411609 : Forces 13 101 15 [1,11,9,7,0,4,0,6,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step411610 : Forces 13 101 15 [1,11,9,7,14,4,0,6,0,8,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step411611 : Forces 13 101 15 [1,11,9,7,0,4,14,6,0,8,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step411612 : Forces 13 101 15 [1,11,9,7,0,4,0,6,14,8,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step364042 : Forces 13 101 14 [1,11,9,7,0,4,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step411609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411610⟩, True.intro⟩, step411611⟩, True.intro⟩, step411612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280437 : Forces 13 101 13 [1,11,9,7,0,4,0,6,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step364042
  decide +kernel

theorem step192281 : Forces 13 101 12 [1,11,9,7,0,4,0,6,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step280437
  decide +kernel

theorem step192282 : Forces 13 101 12 [1,0,9,7,11,4,0,6,0,8,2,3] [] Required := by
  refine priced 9999 [(385,p 0x3262504c939841ca1ce4162882),(384,p 0x32525044839841ca1ce4122082),(769,p 0x1925282241cc1ce5122082)] ?_
  decide +kernel

theorem step280438 : Forces 13 101 13 [1,0,9,7,0,4,11,6,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step280439 : Forces 13 101 13 [1,12,9,7,0,4,11,6,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step280440 : Forces 13 101 13 [1,0,9,7,12,4,11,6,0,8,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step280441 : Forces 13 101 13 [1,0,9,7,0,4,11,6,12,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step192283 : Forces 13 101 12 [1,0,9,7,0,4,11,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step280438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step280439⟩, True.intro⟩, True.intro⟩, step280440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192284 : Forces 13 101 12 [1,0,9,7,0,4,0,6,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step120690 : Forces 13 101 11 [1,0,9,7,0,4,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step192280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192281⟩, True.intro⟩, True.intro⟩, step192282⟩, True.intro⟩, step192283⟩, True.intro⟩, step192284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65726 : Forces 13 101 10 [1,0,9,7,0,4,0,6,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step120690
  decide +kernel

theorem step65727 : Forces 13 101 10 [1,0,0,7,9,4,0,6,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step65728 : Forces 13 101 10 [1,0,0,7,0,4,9,6,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step65729 : Forces 13 101 10 [1,0,0,7,0,4,0,6,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step31033 : Forces 13 101 9 [1,0,0,7,0,4,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step65724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65725⟩, step65726⟩, True.intro⟩, step65727⟩, True.intro⟩, step65728⟩, True.intro⟩, step65729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14139 : Forces 13 101 8 [1,0,0,7,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step31027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31028⟩, step31029⟩, True.intro⟩, step31030⟩, True.intro⟩, step31031⟩, True.intro⟩, step31032⟩, step31033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31034 : Forces 13 101 9 [1,0,0,0,7,4,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step120691 : Forces 13 101 11 [1,8,0,0,7,4,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step280442 : Forces 13 101 13 [1,8,10,0,7,4,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280443 : Forces 13 101 13 [1,8,10,12,7,4,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step280444 : Forces 13 101 13 [1,8,10,0,7,4,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step280445 : Forces 13 101 13 [1,8,10,0,7,4,0,6,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step364043 : Forces 13 101 14 [1,8,10,0,7,4,0,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435589 : Forces 13 101 16 [1,8,10,13,7,4,0,6,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435590 : Forces 13 101 16 [1,8,10,13,7,4,15,6,0,12,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step435591 : Forces 13 101 16 [1,8,10,13,7,4,0,6,15,12,2,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step411613 : Forces 13 101 15 [1,8,10,13,7,4,0,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step435589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435590⟩, True.intro⟩, step435591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364044 : Forces 13 101 14 [1,8,10,13,7,4,0,6,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411613
  decide +kernel

theorem step364045 : Forces 13 101 14 [1,8,10,0,7,4,13,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step364046 : Forces 13 101 14 [1,8,10,0,7,4,0,6,13,12,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step280446 : Forces 13 101 13 [1,8,10,0,7,4,0,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step364043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364044⟩, True.intro⟩, True.intro⟩, step364045⟩, True.intro⟩, step364046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192285 : Forces 13 101 12 [1,8,10,0,7,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280443⟩, True.intro⟩, True.intro⟩, step280444⟩, True.intro⟩, step280445⟩, step280446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120692 : Forces 13 101 11 [1,8,10,0,7,4,0,6,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192285
  decide +kernel

theorem step280447 : Forces 13 101 13 [1,8,0,10,7,4,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step280448 : Forces 13 101 13 [1,8,12,10,7,4,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step280449 : Forces 13 101 13 [1,8,0,10,7,4,12,6,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281293894984a4a34518828c2),(1000,p 0xca64a501c318818c2),(333,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step364047 : Forces 13 101 14 [1,8,0,10,7,4,0,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step364048 : Forces 13 101 14 [1,8,13,10,7,4,0,6,12,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step364049 : Forces 13 101 14 [1,8,0,10,7,4,13,6,12,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step364050 : Forces 13 101 14 [1,8,0,10,7,4,0,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280450 : Forces 13 101 13 [1,8,0,10,7,4,0,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step364047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364049⟩, True.intro⟩, True.intro⟩, step364050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280451 : Forces 13 101 13 [1,8,0,10,7,4,0,6,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192286 : Forces 13 101 12 [1,8,0,10,7,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280449⟩, True.intro⟩, step280450⟩, step280451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120693 : Forces 13 101 11 [1,8,0,10,7,4,0,6,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192286
  decide +kernel

theorem step120694 : Forces 13 101 11 [1,8,0,0,7,4,10,6,0,0,2,3] [] Required := by
  refine priced 9999 [(64,p 0x1964c4a0624e312618929344818840c2),(254,p 0x1964c4a0624e312616929344818840c2),(64,p 0x1964c4a0624e31261692933c618830c2),(1147,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step280452 : Forces 13 101 13 [1,8,0,0,7,4,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step364051 : Forces 13 101 14 [1,8,12,0,7,4,0,6,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step364052 : Forces 13 101 14 [1,8,12,13,7,4,0,6,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step411614 : Forces 13 101 15 [1,8,12,0,7,4,13,6,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411615 : Forces 13 101 15 [1,8,12,14,7,4,13,6,10,0,2,3] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step411616 : Forces 13 101 15 [1,8,12,0,7,4,13,6,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step364053 : Forces 13 101 14 [1,8,12,0,7,4,13,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step411614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411617 : Forces 13 101 15 [1,8,12,0,7,4,0,6,10,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step411618 : Forces 13 101 15 [1,8,12,14,7,4,0,6,10,13,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step411619 : Forces 13 101 15 [1,8,12,0,7,4,14,6,10,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step364054 : Forces 13 101 14 [1,8,12,0,7,4,0,6,10,13,2,3] [] Required := by
  refine splitGap ?_ step411617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411618⟩, True.intro⟩, True.intro⟩, step411619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280453 : Forces 13 101 13 [1,8,12,0,7,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step364051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364052⟩, True.intro⟩, True.intro⟩, step364053⟩, True.intro⟩, True.intro⟩, step364054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364055 : Forces 13 101 14 [1,8,0,12,7,4,0,6,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step364056 : Forces 13 101 14 [1,8,13,12,7,4,0,6,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step364057 : Forces 13 101 14 [1,8,0,12,7,4,13,6,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step364058 : Forces 13 101 14 [1,8,0,12,7,4,0,6,10,13,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step280454 : Forces 13 101 13 [1,8,0,12,7,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step364055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364057⟩, True.intro⟩, True.intro⟩, step364058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280455 : Forces 13 101 13 [1,8,0,0,7,4,12,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280456 : Forces 13 101 13 [1,8,0,0,7,4,0,6,10,12,2,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step192287 : Forces 13 101 12 [1,8,0,0,7,4,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280453⟩, step280454⟩, True.intro⟩, True.intro⟩, step280455⟩, True.intro⟩, True.intro⟩, step280456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120695 : Forces 13 101 11 [1,8,0,0,7,4,0,6,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192287
  decide +kernel

theorem step120696 : Forces 13 101 11 [1,8,0,0,7,4,0,6,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step65730 : Forces 13 101 10 [1,8,0,0,7,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120692⟩, step120693⟩, True.intro⟩, True.intro⟩, step120694⟩, True.intro⟩, step120695⟩, step120696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31035 : Forces 13 101 9 [1,8,0,0,7,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65730
  decide +kernel

theorem step65731 : Forces 13 101 10 [1,0,8,0,7,4,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step280457 : Forces 13 101 13 [1,9,8,0,7,4,0,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280458 : Forces 13 101 13 [1,9,8,12,7,4,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280459 : Forces 13 101 13 [1,9,8,0,7,4,12,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step280460 : Forces 13 101 13 [1,9,8,0,7,4,0,6,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280461 : Forces 13 101 13 [1,9,8,0,7,4,0,6,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192288 : Forces 13 101 12 [1,9,8,0,7,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280458⟩, True.intro⟩, True.intro⟩, step280459⟩, True.intro⟩, step280460⟩, step280461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120697 : Forces 13 101 11 [1,9,8,0,7,4,0,6,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192288
  decide +kernel

theorem step65732 : Forces 13 101 10 [1,9,8,0,7,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120697
  decide +kernel

theorem step65733 : Forces 13 101 10 [1,0,8,9,7,4,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65734 : Forces 13 101 10 [1,0,8,0,7,4,9,6,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65735 : Forces 13 101 10 [1,0,8,0,7,4,0,6,9,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step65736 : Forces 13 101 10 [1,0,8,0,7,4,0,6,0,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step31036 : Forces 13 101 9 [1,0,8,0,7,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65732⟩, True.intro⟩, step65733⟩, True.intro⟩, True.intro⟩, step65734⟩, True.intro⟩, step65735⟩, step65736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31037 : Forces 13 101 9 [1,0,0,8,7,4,0,6,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step31038 : Forces 13 101 9 [1,0,0,0,7,4,8,6,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31039 : Forces 13 101 9 [1,0,0,0,7,4,0,6,8,0,2,3] [] Required := by
  refine priced 10001 [(370,p 0x32629231482649cc24e5226962882),(649,p 0x32629231482649cc20e51a6922082),(92,p 0x32629231482649cc20e51a48e1882),(741,p 0x38a1082)] ?_
  decide +kernel

theorem step31040 : Forces 13 101 9 [1,0,0,0,7,4,0,6,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1931282641cc20e51e6922082),(238,p 0x1931282641cc20e51a58e1882),(238,p 0x1929282241cc20e51a58e1882),(1191,p 0x1ce71238a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step14140 : Forces 13 101 8 [1,0,0,0,7,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step31034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31035⟩, step31036⟩, step31037⟩, True.intro⟩, True.intro⟩, step31038⟩, True.intro⟩, step31039⟩, step31040⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
