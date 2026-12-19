import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36718 : Forces 13 101 9 [1,4,7,0,0,3,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step36719 : Forces 13 101 9 [1,4,7,8,0,3,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step36720 : Forces 13 101 9 [1,4,7,0,8,3,0,6,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step36721 : Forces 13 101 9 [1,4,7,0,0,3,8,6,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step77487 : Forces 13 101 10 [1,4,7,0,0,3,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step77488 : Forces 13 101 10 [1,4,7,9,0,3,0,6,8,0,0,2] [] Required := by
  refine priced 10005 [(426,p 0x32c98a48c520992731118a40c51862883142),(1489,p 0x32c94a49120e61a2948),(213,p 0x325294447398314a),(106,p 0x62d6)] ?_
  decide +kernel

theorem step77489 : Forces 13 101 10 [1,4,7,0,9,3,0,6,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77490 : Forces 13 101 10 [1,4,7,0,0,3,9,6,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77491 : Forces 13 101 10 [1,4,7,0,0,3,0,6,8,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step77492 : Forces 13 101 10 [1,4,7,0,0,3,0,6,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36722 : Forces 13 101 9 [1,4,7,0,0,3,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step77487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77488⟩, step77489⟩, True.intro⟩, step77490⟩, True.intro⟩, True.intro⟩, step77491⟩, step77492⟩, True.intro⟩
  decide +kernel

theorem step77493 : Forces 13 101 10 [1,4,7,0,0,3,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77494 : Forces 13 101 10 [1,4,7,9,0,3,0,6,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77495 : Forces 13 101 10 [1,4,7,0,9,3,0,6,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77496 : Forces 13 101 10 [1,4,7,0,0,3,9,6,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77497 : Forces 13 101 10 [1,4,7,0,0,3,0,6,9,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step77498 : Forces 13 101 10 [1,4,7,0,0,3,0,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36723 : Forces 13 101 9 [1,4,7,0,0,3,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step77493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77494⟩, step77495⟩, True.intro⟩, step77496⟩, True.intro⟩, step77497⟩, True.intro⟩, step77498⟩, True.intro⟩
  decide +kernel

theorem step77499 : Forces 13 101 10 [1,4,7,0,0,3,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step77500 : Forces 13 101 10 [1,4,7,9,0,3,0,6,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step77501 : Forces 13 101 10 [1,4,7,0,9,3,0,6,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77502 : Forces 13 101 10 [1,4,7,0,0,3,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step379728 : Forces 13 101 14 [1,4,7,0,0,3,0,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step419773 : Forces 13 101 15 [1,4,7,13,0,3,0,6,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step419774 : Forces 13 101 15 [1,4,7,13,14,3,0,6,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step419775 : Forces 13 101 15 [1,4,7,13,0,3,14,6,9,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step419776 : Forces 13 101 15 [1,4,7,13,0,3,0,6,9,14,8,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step379729 : Forces 13 101 14 [1,4,7,13,0,3,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step419773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419774⟩, True.intro⟩, step419775⟩, True.intro⟩, True.intro⟩, step419776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379730 : Forces 13 101 14 [1,4,7,0,13,3,0,6,9,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x52943c73982108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step379731 : Forces 13 101 14 [1,4,7,0,0,3,13,6,9,0,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5246922106),(3333,p 0x294a1a2108)] ?_
  decide +kernel

theorem step419777 : Forces 13 101 15 [1,4,7,0,0,3,0,6,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step419778 : Forces 13 101 15 [1,4,7,14,0,3,0,6,9,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step419779 : Forces 13 101 15 [1,4,7,0,14,3,0,6,9,13,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step419780 : Forces 13 101 15 [1,4,7,0,0,3,14,6,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step379732 : Forces 13 101 14 [1,4,7,0,0,3,0,6,9,13,8,2] [] Required := by
  refine splitGap ?_ step419777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419778⟩, step419779⟩, True.intro⟩, step419780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307213 : Forces 13 101 13 [1,4,7,0,0,3,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step379728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379729⟩, step379730⟩, True.intro⟩, step379731⟩, True.intro⟩, True.intro⟩, step379732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214626 : Forces 13 101 12 [1,4,7,0,0,3,0,6,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step307213
  decide +kernel

theorem step137774 : Forces 13 101 11 [1,4,7,0,0,3,0,6,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step214626
  decide +kernel

theorem step77503 : Forces 13 101 10 [1,4,7,0,0,3,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137774
  decide +kernel

theorem step379733 : Forces 13 101 14 [1,4,7,0,0,3,0,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step379734 : Forces 13 101 14 [1,4,7,13,0,3,0,6,0,9,8,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step419781 : Forces 13 101 15 [1,4,7,0,13,3,0,6,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step439156 : Forces 13 101 16 [1,4,7,14,13,3,0,6,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step439157 : Forces 13 101 16 [1,4,7,14,13,3,15,6,0,9,8,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step439158 : Forces 13 101 16 [1,4,7,14,13,3,0,6,15,9,8,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step419782 : Forces 13 101 15 [1,4,7,14,13,3,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step439156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439157⟩, True.intro⟩, step439158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419783 : Forces 13 101 15 [1,4,7,0,13,3,14,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step439159 : Forces 13 101 16 [1,4,7,0,13,3,0,6,14,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439160 : Forces 13 101 16 [1,4,7,15,13,3,0,6,14,9,8,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step439161 : Forces 13 101 16 [1,4,7,0,13,3,15,6,14,9,8,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step419784 : Forces 13 101 15 [1,4,7,0,13,3,0,6,14,9,8,2] [] Required := by
  refine splitGap ?_ step439159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439160⟩, True.intro⟩, True.intro⟩, step439161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379735 : Forces 13 101 14 [1,4,7,0,13,3,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step419781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419782⟩, True.intro⟩, True.intro⟩, step419783⟩, True.intro⟩, step419784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379736 : Forces 13 101 14 [1,4,7,0,0,3,13,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step379737 : Forces 13 101 14 [1,4,7,0,0,3,0,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step307214 : Forces 13 101 13 [1,4,7,0,0,3,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step379733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379734⟩, step379735⟩, True.intro⟩, step379736⟩, True.intro⟩, step379737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214627 : Forces 13 101 12 [1,4,7,0,0,3,0,6,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step307214
  decide +kernel

theorem step137775 : Forces 13 101 11 [1,4,7,0,0,3,0,6,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step214627
  decide +kernel

theorem step77504 : Forces 13 101 10 [1,4,7,0,0,3,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step137775
  decide +kernel

theorem step36724 : Forces 13 101 9 [1,4,7,0,0,3,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step77499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77500⟩, step77501⟩, True.intro⟩, step77502⟩, True.intro⟩, step77503⟩, step77504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16445 : Forces 13 101 8 [1,4,7,0,0,3,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step36718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36719⟩, step36720⟩, True.intro⟩, step36721⟩, True.intro⟩, step36722⟩, step36723⟩, step36724⟩, True.intro⟩
  decide +kernel

theorem step36725 : Forces 13 101 9 [1,4,0,7,0,3,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36726 : Forces 13 101 9 [1,4,8,7,0,3,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step36727 : Forces 13 101 9 [1,4,0,7,8,3,0,6,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step77505 : Forces 13 101 10 [1,4,0,7,0,3,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step77506 : Forces 13 101 10 [1,4,9,7,0,3,8,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step77507 : Forces 13 101 10 [1,4,0,7,9,3,8,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step77508 : Forces 13 101 10 [1,4,0,7,0,3,8,6,9,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step137776 : Forces 13 101 11 [1,4,0,7,0,3,8,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137777 : Forces 13 101 11 [1,4,10,7,0,3,8,6,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step137778 : Forces 13 101 11 [1,4,0,7,10,3,8,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step137779 : Forces 13 101 11 [1,4,0,7,0,3,8,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step379738 : Forces 13 101 14 [1,4,0,7,0,3,8,6,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379739 : Forces 13 101 14 [1,4,13,7,0,3,8,6,0,9,10,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step379740 : Forces 13 101 14 [1,4,0,7,13,3,8,6,0,9,10,2] [] Required := by
  refine priced 6 [(1,p 0xa94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step379741 : Forces 13 101 14 [1,4,0,7,0,3,8,6,13,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307215 : Forces 13 101 13 [1,4,0,7,0,3,8,6,0,9,10,2] [] Required := by
  refine splitGap ?_ step379738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379739⟩, True.intro⟩, step379740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214628 : Forces 13 101 12 [1,4,0,7,0,3,8,6,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step307215
  decide +kernel

theorem step137780 : Forces 13 101 11 [1,4,0,7,0,3,8,6,0,9,10,2] [] Required := by
  refine advance 5 7 ?_ step214628
  decide +kernel

theorem step77509 : Forces 13 101 10 [1,4,0,7,0,3,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step137776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137777⟩, True.intro⟩, step137778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137779⟩, True.intro⟩, step137780⟩, True.intro⟩
  decide +kernel

theorem step77510 : Forces 13 101 10 [1,4,0,7,0,3,8,6,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36728 : Forces 13 101 9 [1,4,0,7,0,3,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step77505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77506⟩, True.intro⟩, step77507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77508⟩, step77509⟩, step77510⟩, True.intro⟩
  decide +kernel

theorem step77511 : Forces 13 101 10 [1,4,0,7,0,3,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77512 : Forces 13 101 10 [1,4,9,7,0,3,0,6,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step77513 : Forces 13 101 10 [1,4,0,7,9,3,0,6,8,0,0,2] [] Required := by
  refine priced 10000 [(217,p 0x32c98a48c520c94730a39449c844718838c2),(544,p 0x32c98a48c520992730839441c834618830c2),(1739,p 0x325294)] ?_
  decide +kernel

theorem step77514 : Forces 13 101 10 [1,4,0,7,0,3,9,6,8,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step77515 : Forces 13 101 10 [1,4,0,7,0,3,0,6,8,9,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137781 : Forces 13 101 11 [1,4,0,7,0,3,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137782 : Forces 13 101 11 [1,4,10,7,0,3,0,6,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step137783 : Forces 13 101 11 [1,4,0,7,10,3,0,6,8,0,9,2] [] Required := by
  refine priced 9997 [(500,p 0xc98a48c520a94730939449c834618830c2),(333,p 0xc98a48c520992730839439c834618830c2),(1500,p 0x5294)] ?_
  decide +kernel

theorem step137784 : Forces 13 101 11 [1,4,0,7,0,3,10,6,8,0,9,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c5205a8e294626414834618830c2),(667,p 0x32629229481e314824418820c2),(333,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step307216 : Forces 13 101 13 [1,4,0,7,0,3,0,6,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307217 : Forces 13 101 13 [1,4,12,7,0,3,0,6,8,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step307218 : Forces 13 101 13 [1,4,0,7,12,3,0,6,8,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step307219 : Forces 13 101 13 [1,4,0,7,0,3,12,6,8,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214629 : Forces 13 101 12 [1,4,0,7,0,3,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step307216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307217⟩, True.intro⟩, step307218⟩, True.intro⟩, step307219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137785 : Forces 13 101 11 [1,4,0,7,0,3,0,6,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step214629
  decide +kernel

theorem step77516 : Forces 13 101 10 [1,4,0,7,0,3,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step137781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137782⟩, True.intro⟩, step137783⟩, True.intro⟩, step137784⟩, True.intro⟩, True.intro⟩, step137785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36729 : Forces 13 101 9 [1,4,0,7,0,3,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step77511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77512⟩, True.intro⟩, step77513⟩, True.intro⟩, step77514⟩, True.intro⟩, True.intro⟩, step77515⟩, step77516⟩, True.intro⟩
  decide +kernel

theorem step77517 : Forces 13 101 10 [1,4,0,7,0,3,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77518 : Forces 13 101 10 [1,4,9,7,0,3,0,6,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77519 : Forces 13 101 10 [1,4,0,7,9,3,0,6,0,8,0,2] [] Required := by
  refine priced 51 [(3,p 0x3262d464c4a0a94730939441c83c618830c2),(1,p 0x3262d464c4a0992730839439c834618830c2),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step137786 : Forces 13 101 11 [1,4,0,7,0,3,9,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137787 : Forces 13 101 11 [1,4,10,7,0,3,9,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step137788 : Forces 13 101 11 [1,4,0,7,10,3,9,6,0,8,0,2] [] Required := by
  refine priced 10004 [(680,p 0xc98b519312814938a4984a4a3c618830c2),(97,p 0x19316a32625034618830c2)] ?_
  decide +kernel

theorem step137789 : Forces 13 101 11 [1,4,0,7,0,3,9,6,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step137790 : Forces 13 101 11 [1,4,0,7,0,3,9,6,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77520 : Forces 13 101 10 [1,4,0,7,0,3,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step137786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137787⟩, True.intro⟩, step137788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137789⟩, True.intro⟩, step137790⟩, True.intro⟩
  decide +kernel

theorem step137791 : Forces 13 101 11 [1,4,0,7,0,3,0,6,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137792 : Forces 13 101 11 [1,4,10,7,0,3,0,6,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step137793 : Forces 13 101 11 [1,4,0,7,10,3,0,6,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step137794 : Forces 13 101 11 [1,4,0,7,0,3,10,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step214630 : Forces 13 101 12 [1,4,0,7,0,3,0,6,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214631 : Forces 13 101 12 [1,4,11,7,0,3,0,6,9,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step214632 : Forces 13 101 12 [1,4,0,7,11,3,0,6,9,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step214633 : Forces 13 101 12 [1,4,0,7,0,3,11,6,9,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step137795 : Forces 13 101 11 [1,4,0,7,0,3,0,6,9,8,10,2] [] Required := by
  refine splitGap ?_ step214630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214631⟩, True.intro⟩, step214632⟩, True.intro⟩, step214633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77521 : Forces 13 101 10 [1,4,0,7,0,3,0,6,9,8,0,2] [] Required := by
  refine splitGap ?_ step137791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137792⟩, True.intro⟩, step137793⟩, True.intro⟩, step137794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137795⟩, True.intro⟩
  decide +kernel

theorem step137796 : Forces 13 101 11 [1,4,0,7,0,3,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137797 : Forces 13 101 11 [1,4,10,7,0,3,0,6,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step137798 : Forces 13 101 11 [1,4,0,7,10,3,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step137799 : Forces 13 101 11 [1,4,0,7,0,3,10,6,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step307220 : Forces 13 101 13 [1,4,0,7,0,3,0,6,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307221 : Forces 13 101 13 [1,4,12,7,0,3,0,6,10,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step307222 : Forces 13 101 13 [1,4,0,7,12,3,0,6,10,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step307223 : Forces 13 101 13 [1,4,0,7,0,3,12,6,10,8,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step214634 : Forces 13 101 12 [1,4,0,7,0,3,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step307220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307221⟩, True.intro⟩, step307222⟩, True.intro⟩, step307223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137800 : Forces 13 101 11 [1,4,0,7,0,3,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step214634
  decide +kernel

theorem step77522 : Forces 13 101 10 [1,4,0,7,0,3,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step137796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137797⟩, True.intro⟩, step137798⟩, True.intro⟩, step137799⟩, True.intro⟩, step137800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36730 : Forces 13 101 9 [1,4,0,7,0,3,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step77517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77518⟩, True.intro⟩, step77519⟩, True.intro⟩, step77520⟩, True.intro⟩, step77521⟩, True.intro⟩, step77522⟩, True.intro⟩
  decide +kernel

theorem step77523 : Forces 13 101 10 [1,4,0,7,0,3,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77524 : Forces 13 101 10 [1,4,9,7,0,3,0,6,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step77525 : Forces 13 101 10 [1,4,0,7,9,3,0,6,0,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x2a4a52),(3,p 0x5294)] ?_
  decide +kernel

theorem step214635 : Forces 13 101 12 [1,4,0,7,0,3,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step214636 : Forces 13 101 12 [1,4,11,7,0,3,9,6,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step214637 : Forces 13 101 12 [1,4,0,7,11,3,9,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step379742 : Forces 13 101 14 [1,4,0,7,0,3,9,6,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379743 : Forces 13 101 14 [1,4,13,7,0,3,9,6,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step379744 : Forces 13 101 14 [1,4,0,7,13,3,9,6,11,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step379745 : Forces 13 101 14 [1,4,0,7,0,3,9,6,11,13,8,2] [] Required := by
  refine priced 9996 [(270,p 0x2649483c618830c2),(1081,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step307224 : Forces 13 101 13 [1,4,0,7,0,3,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step379742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379743⟩, True.intro⟩, step379744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214638 : Forces 13 101 12 [1,4,0,7,0,3,9,6,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step307224
  decide +kernel

theorem step379746 : Forces 13 101 14 [1,4,0,7,0,3,9,6,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379747 : Forces 13 101 14 [1,4,13,7,0,3,9,6,0,11,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step419785 : Forces 13 101 15 [1,4,0,7,13,3,9,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419786 : Forces 13 101 15 [1,4,14,7,13,3,9,6,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step419787 : Forces 13 101 15 [1,4,0,7,13,3,9,6,14,11,8,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step379748 : Forces 13 101 14 [1,4,0,7,13,3,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step419785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379749 : Forces 13 101 14 [1,4,0,7,0,3,9,6,13,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307225 : Forces 13 101 13 [1,4,0,7,0,3,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step379746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379747⟩, True.intro⟩, step379748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214639 : Forces 13 101 12 [1,4,0,7,0,3,9,6,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step307225
  decide +kernel

theorem step137801 : Forces 13 101 11 [1,4,0,7,0,3,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step214635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214636⟩, True.intro⟩, step214637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214638⟩, step214639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77526 : Forces 13 101 10 [1,4,0,7,0,3,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137801
  decide +kernel

theorem step214640 : Forces 13 101 12 [1,4,0,7,0,3,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214641 : Forces 13 101 12 [1,4,11,7,0,3,0,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step214642 : Forces 13 101 12 [1,4,0,7,11,3,0,6,9,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step307226 : Forces 13 101 13 [1,4,0,7,0,3,11,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307227 : Forces 13 101 13 [1,4,12,7,0,3,11,6,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step307228 : Forces 13 101 13 [1,4,0,7,12,3,11,6,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step307229 : Forces 13 101 13 [1,4,0,7,0,3,11,6,9,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step214643 : Forces 13 101 12 [1,4,0,7,0,3,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step307226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307227⟩, True.intro⟩, step307228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307230 : Forces 13 101 13 [1,4,0,7,0,3,0,6,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307231 : Forces 13 101 13 [1,4,12,7,0,3,0,6,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step307232 : Forces 13 101 13 [1,4,0,7,12,3,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step307233 : Forces 13 101 13 [1,4,0,7,0,3,12,6,9,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214644 : Forces 13 101 12 [1,4,0,7,0,3,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step307230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307231⟩, True.intro⟩, step307232⟩, True.intro⟩, step307233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137802 : Forces 13 101 11 [1,4,0,7,0,3,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step214640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214641⟩, True.intro⟩, step214642⟩, True.intro⟩, step214643⟩, True.intro⟩, True.intro⟩, step214644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77527 : Forces 13 101 10 [1,4,0,7,0,3,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137802
  decide +kernel

theorem step214645 : Forces 13 101 12 [1,4,0,7,0,3,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214646 : Forces 13 101 12 [1,4,11,7,0,3,0,6,0,9,8,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step307234 : Forces 13 101 13 [1,4,0,7,11,3,0,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307235 : Forces 13 101 13 [1,4,12,7,11,3,0,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step307236 : Forces 13 101 13 [1,4,0,7,11,3,12,6,0,9,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step307237 : Forces 13 101 13 [1,4,0,7,11,3,0,6,12,9,8,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step214647 : Forces 13 101 12 [1,4,0,7,11,3,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step307234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307236⟩, True.intro⟩, step307237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214648 : Forces 13 101 12 [1,4,0,7,0,3,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step214649 : Forces 13 101 12 [1,4,0,7,0,3,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step137803 : Forces 13 101 11 [1,4,0,7,0,3,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step214645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214646⟩, True.intro⟩, step214647⟩, True.intro⟩, step214648⟩, True.intro⟩, step214649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77528 : Forces 13 101 10 [1,4,0,7,0,3,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step137803
  decide +kernel

theorem step36731 : Forces 13 101 9 [1,4,0,7,0,3,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step77523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77524⟩, True.intro⟩, step77525⟩, True.intro⟩, step77526⟩, True.intro⟩, step77527⟩, step77528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16446 : Forces 13 101 8 [1,4,0,7,0,3,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step36725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36726⟩, True.intro⟩, step36727⟩, True.intro⟩, step36728⟩, True.intro⟩, step36729⟩, step36730⟩, step36731⟩, True.intro⟩
  decide +kernel

theorem step36732 : Forces 13 101 9 [1,4,0,0,7,3,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step36733 : Forces 13 101 9 [1,4,8,0,7,3,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(577,p 0x65964c4a0a92730939478c41862083102),(192,p 0x65964c4a0992730839478c41862083102),(1154,p 0x195494a439ce),(769,p 0x64a52839ce)] ?_
  decide +kernel

theorem step36734 : Forces 13 101 9 [1,4,0,8,7,3,0,6,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step36735 : Forces 13 101 9 [1,4,0,0,7,3,8,6,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x65964c4a0524e29261492913c718838c2),(476,p 0xcb2a92940b1c318818c2),(477,p 0x32c92948b1c318818c2),(952,p 0xcaa4a52)] ?_
  decide +kernel

theorem step77529 : Forces 13 101 10 [1,4,0,0,7,3,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step77530 : Forces 13 101 10 [1,4,9,0,7,3,0,6,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step77531 : Forces 13 101 10 [1,4,0,9,7,3,0,6,8,0,0,2] [] Required := by
  refine priced 9997 [(735,p 0x32c98a48c520a92730939439c834618830c2),(147,p 0x1964c52452904c939841ca1c318818c2),(736,p 0xc94a50739c18c6)] ?_
  decide +kernel

theorem step77532 : Forces 13 101 10 [1,4,0,0,7,3,9,6,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step77533 : Forces 13 101 10 [1,4,0,0,7,3,0,6,8,9,0,2] [] Required := by
  refine priced 10003 [(741,p 0x3262d4316918b41528e612728f34618830c2),(370,p 0x64c5a888e73091c318818c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step307238 : Forces 13 101 13 [1,4,0,0,7,3,0,6,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379750 : Forces 13 101 14 [1,4,12,0,7,3,0,6,8,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379751 : Forces 13 101 14 [1,4,12,13,7,3,0,6,8,0,9,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step379752 : Forces 13 101 14 [1,4,12,0,7,3,13,6,8,0,9,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step439162 : Forces 13 101 16 [1,4,12,0,7,3,0,6,8,13,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439163 : Forces 13 101 16 [1,4,12,15,7,3,0,6,8,13,9,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step439164 : Forces 13 101 16 [1,4,12,0,7,3,15,6,8,13,9,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step419788 : Forces 13 101 15 [1,4,12,0,7,3,0,6,8,13,9,2] [] Required := by
  refine splitGap ?_ step439162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439163⟩, True.intro⟩, True.intro⟩, step439164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379753 : Forces 13 101 14 [1,4,12,0,7,3,0,6,8,13,9,2] [] Required := by
  refine advance 7 9 ?_ step419788
  decide +kernel

theorem step307239 : Forces 13 101 13 [1,4,12,0,7,3,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step379750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379751⟩, True.intro⟩, True.intro⟩, step379752⟩, True.intro⟩, True.intro⟩, step379753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307240 : Forces 13 101 13 [1,4,0,12,7,3,0,6,8,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step307241 : Forces 13 101 13 [1,4,0,0,7,3,12,6,8,0,9,2] [] Required := by
  refine priced 20 [(1,p 0x326292314814a39134618830c2),(2,p 0xc94a48d1c318818c2),(2,p 0xa52818c6)] ?_
  decide +kernel

theorem step379754 : Forces 13 101 14 [1,4,0,0,7,3,0,6,8,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step439165 : Forces 13 101 16 [1,4,13,0,7,3,0,6,8,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439166 : Forces 13 101 16 [1,4,13,15,7,3,0,6,8,12,9,2] [] Required := by
  refine collision 2 5 7 11 35 ?_
  decide +kernel

theorem step439167 : Forces 13 101 16 [1,4,13,0,7,3,15,6,8,12,9,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step419789 : Forces 13 101 15 [1,4,13,0,7,3,0,6,8,12,9,2] [] Required := by
  refine splitGap ?_ step439165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439166⟩, True.intro⟩, True.intro⟩, step439167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379755 : Forces 13 101 14 [1,4,13,0,7,3,0,6,8,12,9,2] [] Required := by
  refine advance 7 9 ?_ step419789
  decide +kernel

theorem step379756 : Forces 13 101 14 [1,4,0,13,7,3,0,6,8,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step379757 : Forces 13 101 14 [1,4,0,0,7,3,13,6,8,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step307242 : Forces 13 101 13 [1,4,0,0,7,3,0,6,8,12,9,2] [] Required := by
  refine splitGap ?_ step379754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379755⟩, step379756⟩, True.intro⟩, True.intro⟩, step379757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214650 : Forces 13 101 12 [1,4,0,0,7,3,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step307238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307239⟩, step307240⟩, True.intro⟩, True.intro⟩, step307241⟩, True.intro⟩, True.intro⟩, step307242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137804 : Forces 13 101 11 [1,4,0,0,7,3,0,6,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step214650
  decide +kernel

theorem step77534 : Forces 13 101 10 [1,4,0,0,7,3,0,6,8,0,9,2] [] Required := by
  refine advance 4 6 ?_ step137804
  decide +kernel

theorem step36736 : Forces 13 101 9 [1,4,0,0,7,3,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step77529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77530⟩, step77531⟩, True.intro⟩, True.intro⟩, step77532⟩, True.intro⟩, True.intro⟩, step77533⟩, step77534⟩, True.intro⟩
  decide +kernel

theorem step77535 : Forces 13 101 10 [1,4,0,0,7,3,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214651 : Forces 13 101 12 [1,4,9,0,7,3,0,6,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step214652 : Forces 13 101 12 [1,4,9,11,7,3,0,6,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step214653 : Forces 13 101 12 [1,4,9,0,7,3,11,6,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step214654 : Forces 13 101 12 [1,4,9,0,7,3,0,6,11,8,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce),(384,p 0x62d6)] ?_
  decide +kernel

theorem step214655 : Forces 13 101 12 [1,4,9,0,7,3,0,6,0,8,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step137805 : Forces 13 101 11 [1,4,9,0,7,3,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step214651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214652⟩, True.intro⟩, True.intro⟩, step214653⟩, True.intro⟩, step214654⟩, True.intro⟩, step214655⟩, True.intro⟩
  decide +kernel

theorem step77536 : Forces 13 101 10 [1,4,9,0,7,3,0,6,0,8,0,2] [] Required := by
  refine advance 4 6 ?_ step137805
  decide +kernel

theorem step77537 : Forces 13 101 10 [1,4,0,9,7,3,0,6,0,8,0,2] [] Required := by
  refine priced 51 [(3,p 0x3262d464c4a0a94730939441c83c618830c2),(1,p 0x3262d464c4a0992730839439c834618830c2),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step77538 : Forces 13 101 10 [1,4,0,0,7,3,9,6,0,8,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step77539 : Forces 13 101 10 [1,4,0,0,7,3,0,6,9,8,0,2] [] Required := by
  refine priced 10003 [(741,p 0x3262d4316918b41528e612728f34618830c2),(370,p 0x64c5a888e73091c318818c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step307243 : Forces 13 101 13 [1,4,0,0,7,3,0,6,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307244 : Forces 13 101 13 [1,4,12,0,7,3,0,6,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step307245 : Forces 13 101 13 [1,4,0,12,7,3,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step307246 : Forces 13 101 13 [1,4,0,0,7,3,12,6,0,8,9,2] [] Required := by
  refine priced 10000 [(1667,p 0xa94940d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step379758 : Forces 13 101 14 [1,4,0,0,7,3,0,6,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379759 : Forces 13 101 14 [1,4,13,0,7,3,0,6,12,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step379760 : Forces 13 101 14 [1,4,0,13,7,3,0,6,12,8,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step379761 : Forces 13 101 14 [1,4,0,0,7,3,13,6,12,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step307247 : Forces 13 101 13 [1,4,0,0,7,3,0,6,12,8,9,2] [] Required := by
  refine splitGap ?_ step379758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379759⟩, step379760⟩, True.intro⟩, True.intro⟩, step379761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214656 : Forces 13 101 12 [1,4,0,0,7,3,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step307243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307244⟩, step307245⟩, True.intro⟩, True.intro⟩, step307246⟩, True.intro⟩, step307247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137806 : Forces 13 101 11 [1,4,0,0,7,3,0,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step214656
  decide +kernel

theorem step77540 : Forces 13 101 10 [1,4,0,0,7,3,0,6,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step137806
  decide +kernel

theorem step36737 : Forces 13 101 9 [1,4,0,0,7,3,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step77535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77536⟩, step77537⟩, True.intro⟩, True.intro⟩, step77538⟩, True.intro⟩, step77539⟩, True.intro⟩, step77540⟩, True.intro⟩
  decide +kernel

theorem step36738 : Forces 13 101 9 [1,4,0,0,7,3,0,6,0,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16447 : Forces 13 101 8 [1,4,0,0,7,3,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step36732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36733⟩, step36734⟩, True.intro⟩, True.intro⟩, step36735⟩, True.intro⟩, step36736⟩, step36737⟩, step36738⟩, True.intro⟩
  decide +kernel

end Pure13L101
