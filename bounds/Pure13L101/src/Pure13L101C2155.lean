import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21449 : Forces 13 101 8 [3,0,0,0,0,1,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step48835 : Forces 13 101 9 [3,7,0,0,0,1,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99498 : Forces 13 101 10 [3,7,8,0,0,1,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step252992 : Forces 13 101 12 [3,7,8,9,0,1,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step252993 : Forces 13 101 12 [3,7,8,9,11,1,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step252994 : Forces 13 101 12 [3,7,8,9,0,1,11,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step252995 : Forces 13 101 12 [3,7,8,9,0,1,0,5,11,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc4462903146)] ?_
  decide +kernel

theorem step252996 : Forces 13 101 12 [3,7,8,9,0,1,0,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step165640 : Forces 13 101 11 [3,7,8,9,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step252992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252993⟩, True.intro⟩, step252994⟩, True.intro⟩, step252995⟩, step252996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99499 : Forces 13 101 10 [3,7,8,9,0,1,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165640
  decide +kernel

theorem step99500 : Forces 13 101 10 [3,7,8,0,9,1,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99501 : Forces 13 101 10 [3,7,8,0,0,1,9,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 15 ?_
  decide +kernel

theorem step99502 : Forces 13 101 10 [3,7,8,0,0,1,0,5,9,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e62268c41842082102)] ?_
  decide +kernel

theorem step99503 : Forces 13 101 10 [3,7,8,0,0,1,0,5,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48836 : Forces 13 101 9 [3,7,8,0,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99499⟩, step99500⟩, True.intro⟩, step99501⟩, True.intro⟩, step99502⟩, step99503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99504 : Forces 13 101 10 [3,7,0,8,0,1,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252997 : Forces 13 101 12 [3,7,9,8,0,1,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step252998 : Forces 13 101 12 [3,7,9,8,11,1,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step252999 : Forces 13 101 12 [3,7,9,8,0,1,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step253000 : Forces 13 101 12 [3,7,9,8,0,1,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step253001 : Forces 13 101 12 [3,7,9,8,0,1,0,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step165641 : Forces 13 101 11 [3,7,9,8,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step252997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252998⟩, True.intro⟩, step252999⟩, True.intro⟩, step253000⟩, step253001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99505 : Forces 13 101 10 [3,7,9,8,0,1,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165641
  decide +kernel

theorem step99506 : Forces 13 101 10 [3,7,0,8,9,1,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99507 : Forces 13 101 10 [3,7,0,8,0,1,9,5,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99508 : Forces 13 101 10 [3,7,0,8,0,1,0,5,9,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41528e626394834618830c2),(371,p 0x19314918a41324e622314834418820c2),(370,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step253002 : Forces 13 101 12 [3,7,0,8,0,1,0,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253003 : Forces 13 101 12 [3,7,11,8,0,1,0,5,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step253004 : Forces 13 101 12 [3,7,0,8,11,1,0,5,0,9,4,2] [] Required := by
  refine priced 50 [(3,p 0x64c4a0992730839441c834618830c2),(2,p 0x64c4a0992730839441c82c418820c2)] ?_
  decide +kernel

theorem step253005 : Forces 13 101 12 [3,7,0,8,0,1,11,5,0,9,4,2] [] Required := by
  refine priced 10001 [(455,p 0x64c4a04a4e252622394824418820c2),(454,p 0x32525025271e314824418820c2),(2273,p 0x4a5218a50e18c4)] ?_
  decide +kernel

theorem step253006 : Forces 13 101 12 [3,7,0,8,0,1,0,5,11,9,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165642 : Forces 13 101 11 [3,7,0,8,0,1,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step253002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253003⟩, True.intro⟩, step253004⟩, True.intro⟩, step253005⟩, True.intro⟩, step253006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99509 : Forces 13 101 10 [3,7,0,8,0,1,0,5,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step165642
  decide +kernel

theorem step48837 : Forces 13 101 9 [3,7,0,8,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99505⟩, True.intro⟩, step99506⟩, True.intro⟩, step99507⟩, True.intro⟩, step99508⟩, step99509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253007 : Forces 13 101 12 [3,7,0,0,8,1,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348999 : Forces 13 101 13 [3,7,11,0,8,1,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step349000 : Forces 13 101 13 [3,7,11,12,8,1,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step349001 : Forces 13 101 13 [3,7,11,0,8,1,12,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step349002 : Forces 13 101 13 [3,7,11,0,8,1,0,5,12,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41862082102),(278,p 0xc98a48c520992730939478c41842082102),(555,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step349003 : Forces 13 101 13 [3,7,11,0,8,1,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step253008 : Forces 13 101 12 [3,7,11,0,8,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step348999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step349000⟩, True.intro⟩, True.intro⟩, step349001⟩, True.intro⟩, step349002⟩, step349003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253009 : Forces 13 101 12 [3,7,0,11,8,1,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(263,p 0x1964c4a0a94730939441c834618830c2),(395,p 0x1964c4a0992730839441c834618830c2),(263,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step253010 : Forces 13 101 12 [3,7,0,0,8,1,11,5,0,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step253011 : Forces 13 101 12 [3,7,0,0,8,1,0,5,11,0,4,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41528e612728f34618830c2),(263,p 0x19314918a41324e612728f34418820c2),(527,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step349004 : Forces 13 101 13 [3,7,0,0,8,1,0,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step403915 : Forces 13 101 14 [3,7,12,0,8,1,0,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step403916 : Forces 13 101 14 [3,7,12,13,8,1,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step403917 : Forces 13 101 14 [3,7,12,0,8,1,13,5,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step403918 : Forces 13 101 14 [3,7,12,0,8,1,0,5,13,11,4,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step349005 : Forces 13 101 13 [3,7,12,0,8,1,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step403915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403916⟩, True.intro⟩, True.intro⟩, step403917⟩, True.intro⟩, step403918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349006 : Forces 13 101 13 [3,7,0,12,8,1,0,5,0,11,4,2] [] Required := by
  refine priced 5001 [(435,p 0x64c4a0992730839439c834618820c2),(217,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step349007 : Forces 13 101 13 [3,7,0,0,8,1,12,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step349008 : Forces 13 101 13 [3,7,0,0,8,1,0,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step253012 : Forces 13 101 12 [3,7,0,0,8,1,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step349004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349005⟩, step349006⟩, True.intro⟩, True.intro⟩, step349007⟩, True.intro⟩, step349008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165643 : Forces 13 101 11 [3,7,0,0,8,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step253007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253008⟩, step253009⟩, True.intro⟩, True.intro⟩, step253010⟩, True.intro⟩, step253011⟩, step253012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99510 : Forces 13 101 10 [3,7,0,0,8,1,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165643
  decide +kernel

theorem step48838 : Forces 13 101 9 [3,7,0,0,8,1,0,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step99510
  decide +kernel

theorem step48839 : Forces 13 101 9 [3,7,0,0,0,1,8,5,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44d24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step48840 : Forces 13 101 9 [3,7,0,0,0,1,0,5,8,0,4,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step99511 : Forces 13 101 10 [3,7,0,0,0,1,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step253013 : Forces 13 101 12 [3,7,9,0,0,1,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step253014 : Forces 13 101 12 [3,7,9,11,0,1,0,5,0,8,4,2] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step253015 : Forces 13 101 12 [3,7,9,0,11,1,0,5,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step253016 : Forces 13 101 12 [3,7,9,0,0,1,11,5,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step253017 : Forces 13 101 12 [3,7,9,0,0,1,0,5,11,8,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step165644 : Forces 13 101 11 [3,7,9,0,0,1,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step253013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step253014⟩, step253015⟩, True.intro⟩, step253016⟩, True.intro⟩, step253017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99512 : Forces 13 101 10 [3,7,9,0,0,1,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step165644
  decide +kernel

theorem step253018 : Forces 13 101 12 [3,7,0,9,0,1,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253019 : Forces 13 101 12 [3,7,11,9,0,1,0,5,0,8,4,2] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step253020 : Forces 13 101 12 [3,7,0,9,11,1,0,5,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step253021 : Forces 13 101 12 [3,7,0,9,0,1,11,5,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step253022 : Forces 13 101 12 [3,7,0,9,0,1,0,5,11,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165645 : Forces 13 101 11 [3,7,0,9,0,1,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step253018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253019⟩, True.intro⟩, step253020⟩, True.intro⟩, step253021⟩, True.intro⟩, step253022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99513 : Forces 13 101 10 [3,7,0,9,0,1,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step165645
  decide +kernel

theorem step99514 : Forces 13 101 10 [3,7,0,0,9,1,0,5,0,8,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99515 : Forces 13 101 10 [3,7,0,0,0,1,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step99516 : Forces 13 101 10 [3,7,0,0,0,1,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step48841 : Forces 13 101 9 [3,7,0,0,0,1,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step99511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99512⟩, step99513⟩, step99514⟩, True.intro⟩, step99515⟩, True.intro⟩, step99516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21450 : Forces 13 101 8 [3,7,0,0,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48836⟩, step48837⟩, step48838⟩, True.intro⟩, step48839⟩, True.intro⟩, step48840⟩, step48841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48842 : Forces 13 101 9 [3,0,7,0,0,1,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step99517 : Forces 13 101 10 [3,8,7,0,0,1,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step99518 : Forces 13 101 10 [3,8,7,9,0,1,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939888c520628c3144),(834,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step349009 : Forces 13 101 13 [3,8,7,0,9,1,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step349010 : Forces 13 101 13 [3,8,7,12,9,1,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step349011 : Forces 13 101 13 [3,8,7,0,9,1,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step349012 : Forces 13 101 13 [3,8,7,0,9,1,0,5,12,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41862082102),(278,p 0xc98a48c520992730939478c41842082102),(555,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step349013 : Forces 13 101 13 [3,8,7,0,9,1,0,5,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step253023 : Forces 13 101 12 [3,8,7,0,9,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step349009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step349010⟩, True.intro⟩, True.intro⟩, step349011⟩, True.intro⟩, step349012⟩, step349013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165646 : Forces 13 101 11 [3,8,7,0,9,1,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step253023
  decide +kernel

theorem step99519 : Forces 13 101 10 [3,8,7,0,9,1,0,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step165646
  decide +kernel

theorem step99520 : Forces 13 101 10 [3,8,7,0,0,1,9,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 15 ?_
  decide +kernel

theorem step99521 : Forces 13 101 10 [3,8,7,0,0,1,0,5,9,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41528e62678c41862083102),(371,p 0x19314918a41324e62268c41842082102),(370,p 0x19314914a41324e61e68841842082102)] ?_
  decide +kernel

theorem step99522 : Forces 13 101 10 [3,8,7,0,0,1,0,5,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48843 : Forces 13 101 9 [3,8,7,0,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99518⟩, step99519⟩, True.intro⟩, step99520⟩, True.intro⟩, step99521⟩, step99522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48844 : Forces 13 101 9 [3,0,7,8,0,1,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(81,p 0x32c98941324e62241481ca31a3082),(242,p 0x32c98941324e622394818a3122082),(483,p 0x32c96941324e61e314818a3122082),(807,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step48845 : Forces 13 101 9 [3,0,7,0,8,1,0,5,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x32c98941324e610728f18831a2082),(1,p 0x32c98941324e610728d1883122082),(1,p 0x32992941120e60e728910830e1882),(1,p 0x1925291e39cc10840e1882),(3,p 0x1084)] ?_
  decide +kernel

theorem step48846 : Forces 13 101 9 [3,0,7,0,0,1,8,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c94940949c4a4c44d1883122082),(1,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step48847 : Forces 13 101 9 [3,0,7,0,0,1,0,5,8,0,4,2] [] Required := by
  refine priced 10002 [(86,p 0x32629231482649cc4d11c831a3082),(948,p 0x32629231482649cc44d1883122082),(87,p 0x3262922d482649cc44d1883122082),(172,p 0x2241cc34910830e1882)] ?_
  decide +kernel

theorem step48848 : Forces 13 101 9 [3,0,7,0,0,1,0,5,0,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x1325282241cc34910830e1882)] ?_
  decide +kernel

theorem step21451 : Forces 13 101 8 [3,0,7,0,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48843⟩, True.intro⟩, step48844⟩, step48845⟩, True.intro⟩, step48846⟩, True.intro⟩, step48847⟩, step48848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21452 : Forces 13 101 8 [3,0,0,7,0,1,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x65931282649cc4472906922082),(1,p 0x65525282241cc3462904921882)] ?_
  decide +kernel

theorem step21453 : Forces 13 101 8 [3,0,0,0,7,1,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(667,p 0x65931282649cc24e51e69a2082),(166,p 0x65931282649cc20e51a6922082),(334,p 0x65525282241cc20e51a48e1882),(583,p 0xb52838a1082),(83,p 0xe1084)] ?_
  decide +kernel

theorem step21454 : Forces 13 101 8 [3,0,0,0,0,1,7,5,0,0,4,2] [] Required := by
  refine priced 9997 [(149,p 0x659312818938c4989a689e3082),(597,p 0x659292812938949889a4922082),(75,p 0x653252812938949879648e1882),(1045,p 0x194c94a069638e1882),(74,p 0x194c94a069238e1882)] ?_
  decide +kernel

theorem step21455 : Forces 13 101 8 [3,0,0,0,0,1,0,5,7,0,4,2] [] Required := by
  refine priced 9997 [(238,p 0x64c524629064c3989a269a3082),(119,p 0x64c52462904c939899e69a3082),(595,p 0x64c52462904c939889a6922082),(953,p 0xe1084)] ?_
  decide +kernel

theorem step48849 : Forces 13 101 9 [3,0,0,0,0,1,0,5,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step48850 : Forces 13 101 9 [3,8,0,0,0,1,0,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step48851 : Forces 13 101 9 [3,0,8,0,0,1,0,5,0,7,4,2] [] Required := by
  refine priced 10001 [(517,p 0x1931282649cc44d1883122082),(345,p 0x192d282241cc3cd1883122082),(345,p 0x1525282241cc34d10830e1882),(345,p 0x1525282241cc34910830e1882),(345,p 0x25292241cc34910830e1882),(344,p 0xd10840a1082)] ?_
  decide +kernel

theorem step48852 : Forces 13 101 9 [3,0,0,8,0,1,0,5,0,7,4,2] [] Required := by
  refine priced 10001 [(385,p 0x1931282649cc4472906922082),(384,p 0x192d282241cc3c62904922082),(1154,p 0x1525282241cc34629048e1882)] ?_
  decide +kernel

theorem step48853 : Forces 13 101 9 [3,0,0,0,8,1,0,5,0,7,4,2] [] Required := by
  refine priced 10002 [(213,p 0x1931283261cc24e52279a3082),(425,p 0x1931282a51cc24e52269a3082),(107,p 0x1931282241cc20e51a6922082),(1276,p 0x38a1082)] ?_
  decide +kernel

theorem step48854 : Forces 13 101 9 [3,0,0,0,0,1,8,5,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step48855 : Forces 13 101 9 [3,0,0,0,0,1,0,5,8,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step21456 : Forces 13 101 8 [3,0,0,0,0,1,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step48849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48850⟩, step48851⟩, step48852⟩, step48853⟩, True.intro⟩, step48854⟩, True.intro⟩, step48855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10089 : Forces 13 101 7 [3,0,0,0,0,1,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step21449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21450⟩, step21451⟩, step21452⟩, step21453⟩, True.intro⟩, step21454⟩, True.intro⟩, step21455⟩, step21456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4028 : Forces 13 101 6 [3,0,0,0,0,1,0,5,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step10089
  decide +kernel

theorem step21457 : Forces 13 101 8 [3,0,0,0,0,1,0,0,5,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step48856 : Forces 13 101 9 [3,7,0,0,0,1,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99523 : Forces 13 101 10 [3,7,8,0,0,1,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99524 : Forces 13 101 10 [3,7,8,9,0,1,0,0,5,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72903146)] ?_
  decide +kernel

theorem step99525 : Forces 13 101 10 [3,7,8,0,9,1,0,0,5,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99526 : Forces 13 101 10 [3,7,8,0,0,1,9,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99527 : Forces 13 101 10 [3,7,8,0,0,1,0,9,5,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41528e62678c41862083102),(371,p 0x19314918a41324e62268c41842082102),(370,p 0x19314914a41324e61e68841842082102)] ?_
  decide +kernel

theorem step99528 : Forces 13 101 10 [3,7,8,0,0,1,0,0,5,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48857 : Forces 13 101 9 [3,7,8,0,0,1,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step99523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99524⟩, step99525⟩, True.intro⟩, step99526⟩, step99527⟩, True.intro⟩, step99528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48858 : Forces 13 101 9 [3,7,0,8,0,1,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(167,p 0x32629265324e622394834618830c2),(500,p 0x32629265324e622394834418820c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step48859 : Forces 13 101 9 [3,7,0,0,8,1,0,0,5,0,4,2] [] Required := by
  refine priced 9997 [(588,p 0x32629265528e612728f34618830c2),(588,p 0x3262924d120e60e728d24318818c2),(589,p 0x18c6)] ?_
  decide +kernel

theorem step48860 : Forces 13 101 9 [3,7,0,0,0,1,8,0,5,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x32629254941c4a0c44f34418820c2),(1,p 0x32629254941c4a0c44f24418820c2),(4,p 0x3262924c941c4a0c3cd24418820c2),(2,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step48861 : Forces 13 101 9 [3,7,0,0,0,1,0,8,5,0,4,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48862 : Forces 13 101 9 [3,7,0,0,0,1,0,0,5,8,4,2] [] Required := by
  refine priced 40 [(3,p 0xca649cc3cd24418820c2),(1,p 0x9a641cc3cd24418820c2),(4,p 0x99e39cc3cd24318818c2)] ?_
  decide +kernel

theorem step21458 : Forces 13 101 8 [3,7,0,0,0,1,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step48856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48857⟩, step48858⟩, step48859⟩, True.intro⟩, step48860⟩, step48861⟩, True.intro⟩, step48862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48863 : Forces 13 101 9 [3,0,7,0,0,1,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step99529 : Forces 13 101 10 [3,8,7,0,0,1,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99530 : Forces 13 101 10 [3,8,7,9,0,1,0,0,5,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72903146)] ?_
  decide +kernel

theorem step349014 : Forces 13 101 13 [3,8,7,0,9,1,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step349015 : Forces 13 101 13 [3,8,7,12,9,1,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step432141 : Forces 13 101 15 [3,8,7,0,9,1,12,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432142 : Forces 13 101 15 [3,8,7,14,9,1,12,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449268 : Forces 13 101 17 [3,8,7,0,9,1,12,14,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449269 : Forces 13 101 17 [3,8,7,16,9,1,12,14,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step449270 : Forces 13 101 17 [3,8,7,0,9,1,12,14,5,16,4,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step444529 : Forces 13 101 16 [3,8,7,0,9,1,12,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step449268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432143 : Forces 13 101 15 [3,8,7,0,9,1,12,14,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step444529
  decide +kernel

theorem step432144 : Forces 13 101 15 [3,8,7,0,9,1,12,0,5,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step403919 : Forces 13 101 14 [3,8,7,0,9,1,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step432141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432143⟩, True.intro⟩, step432144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349016 : Forces 13 101 13 [3,8,7,0,9,1,12,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step403919
  decide +kernel

theorem step349017 : Forces 13 101 13 [3,8,7,0,9,1,0,12,5,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41862082102),(278,p 0xc98a48c520992730939478c41842082102),(555,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step349018 : Forces 13 101 13 [3,8,7,0,9,1,0,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step253024 : Forces 13 101 12 [3,8,7,0,9,1,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step349014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step349015⟩, True.intro⟩, True.intro⟩, step349016⟩, step349017⟩, True.intro⟩, step349018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165647 : Forces 13 101 11 [3,8,7,0,9,1,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step253024
  decide +kernel

theorem step99531 : Forces 13 101 10 [3,8,7,0,9,1,0,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step165647
  decide +kernel

theorem step99532 : Forces 13 101 10 [3,8,7,0,0,1,9,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(833,p 0x314a)] ?_
  decide +kernel

theorem step99533 : Forces 13 101 10 [3,8,7,0,0,1,0,9,5,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41528e62678c41862083102),(371,p 0x19314918a41324e62268c41842082102),(370,p 0x19314914a41324e61e68841842082102)] ?_
  decide +kernel

theorem step99534 : Forces 13 101 10 [3,8,7,0,0,1,0,0,5,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48864 : Forces 13 101 9 [3,8,7,0,0,1,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step99529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99530⟩, step99531⟩, True.intro⟩, step99532⟩, step99533⟩, True.intro⟩, step99534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48865 : Forces 13 101 9 [3,0,7,8,0,1,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1250,p 0x32629255324e61e314818a3122082),(313,p 0x3252924d11ce61a294814a3122082),(312,p 0x44739c1884)] ?_
  decide +kernel

theorem step48866 : Forces 13 101 9 [3,0,7,0,8,1,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(364,p 0x32629265528e612728f1c831a3082),(60,p 0x32629265324e612728f18831a3082),(243,p 0x32629265324e610728d1883122082),(545,p 0x3262924d120e60e728d10830e1882),(2121,p 0x1084)] ?_
  decide +kernel

theorem step48867 : Forces 13 101 9 [3,0,7,0,0,1,8,0,5,0,4,2] [] Required := by
  refine priced 10001 [(252,p 0x32629264c41c620c4d11c831e3882),(168,p 0x3262924c941c4a0c44f1883122082),(588,p 0x3262924c941c420c3cd1083122082),(337,p 0x325a924c841c420c3c910830e1882),(1092,p 0x1084)] ?_
  decide +kernel

theorem step48868 : Forces 13 101 9 [3,0,7,0,0,1,0,8,5,0,4,2] [] Required := by
  refine priced 10002 [(86,p 0x32629231482649cc4d11c831a3082),(948,p 0x32629231482649cc44d1883122082),(87,p 0x3262922d482649cc44d1883122082),(172,p 0x2241cc34910830e1882)] ?_
  decide +kernel

theorem step48869 : Forces 13 101 9 [3,0,7,0,0,1,0,0,5,8,4,2] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d11c831a3082),(128,p 0xcae59cc45118831a3082),(45,p 0xcaa51cc44f18831a3082),(21,p 0xca241cc44f1883122082),(12,p 0xca241cc44d1083122082),(145,p 0xca241cc3cd1083122082),(762,p 0xaa241cc3cd1083122082),(21,p 0xaa241cc3cd10830e1882),(157,p 0x2a890730f18840e1882),(20,p 0x26890730f18840e1882),(140,p 0x22890730f18840e1882),(66,p 0x22890730d10840e1882),(140,p 0x2278e730d10840e1882)] ?_
  decide +kernel

theorem step21459 : Forces 13 101 8 [3,0,7,0,0,1,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step48863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48864⟩, True.intro⟩, step48865⟩, step48866⟩, True.intro⟩, step48867⟩, step48868⟩, True.intro⟩, step48869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21460 : Forces 13 101 8 [3,0,0,7,0,1,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(65,p 0x64c524ca649cc44829069a2882),(130,p 0x64c524ca649cc4482906962082),(130,p 0x64c524ca649cc3c72906962082),(130,p 0x64c524ca649cc3c72906922082),(649,p 0x64c524aa649cc3c72905922082),(65,p 0x64c524aa649cc3462905922082),(130,p 0x64c524aa239cc3462905922082)] ?_
  decide +kernel

theorem step21461 : Forces 13 101 8 [3,0,0,0,7,1,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e69a2082),(666,p 0x64c5249a241cc1ce51a48e1882),(667,p 0xe1084)] ?_
  decide +kernel

theorem step21462 : Forces 13 101 8 [3,0,0,0,0,1,7,0,5,0,4,2] [] Required := by
  refine priced 9997 [(222,p 0x64c524c98838c4189a279e3082),(111,p 0x64c524992838941879a4922082),(889,p 0x64c524992838841879a4922082),(111,p 0x64c524992838841879a48e1882),(334,p 0x10840629438a1082),(111,p 0xe1084)] ?_
  decide +kernel

theorem step21463 : Forces 13 101 8 [3,0,0,0,0,1,0,7,5,0,4,2] [] Required := by
  refine priced 9997 [(238,p 0x64c524629064c3989a269a3082),(119,p 0x64c52462904c939899e69a3082),(595,p 0x64c52462904c939889a6922082),(953,p 0xe1084)] ?_
  decide +kernel

theorem step21464 : Forces 13 101 8 [3,0,0,0,0,1,0,0,5,7,4,2] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step10090 : Forces 13 101 7 [3,0,0,0,0,1,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step21457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21458⟩, step21459⟩, step21460⟩, step21461⟩, True.intro⟩, step21462⟩, step21463⟩, True.intro⟩, step21464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4029 : Forces 13 101 6 [3,0,0,0,0,1,0,0,5,0,4,2] [] Required := by
  refine advance 10 12 ?_ step10090
  decide +kernel

theorem step4030 : Forces 13 101 6 [3,0,0,0,0,1,0,0,0,5,4,2] [] Required := by
  refine priced 10001 [(714,p 0x65544839879a4922082),(715,p 0x65344839879a48e1882),(714,p 0x55344839869a48e1882)] ?_
  decide +kernel

end Pure13L101
