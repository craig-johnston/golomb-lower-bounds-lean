import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80297 : Forces 13 101 10 [1,5,0,0,0,4,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step80298 : Forces 13 101 10 [1,5,9,0,0,4,3,0,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step218601 : Forces 13 101 12 [1,5,0,9,0,4,3,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218602 : Forces 13 101 12 [1,5,11,9,0,4,3,0,0,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x32aa64a0e21061e3148)] ?_
  decide +kernel

theorem step218603 : Forces 13 101 12 [1,5,0,9,11,4,3,0,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x6554c841c420c24318818c2)] ?_
  decide +kernel

theorem step311702 : Forces 13 101 13 [1,5,0,9,0,4,3,11,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step311703 : Forces 13 101 13 [1,5,12,9,0,4,3,11,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step311704 : Forces 13 101 13 [1,5,0,9,12,4,3,11,0,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xcb2625031271493094944a4844718838c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step311705 : Forces 13 101 13 [1,5,0,9,0,4,3,11,12,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step382881 : Forces 13 101 14 [1,5,0,9,0,4,3,11,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382882 : Forces 13 101 14 [1,5,13,9,0,4,3,11,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step382883 : Forces 13 101 14 [1,5,0,9,13,4,3,11,0,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step382884 : Forces 13 101 14 [1,5,0,9,0,4,3,11,13,12,8,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step311706 : Forces 13 101 13 [1,5,0,9,0,4,3,11,0,12,8,2] [] Required := by
  refine splitGap ?_ step382881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382882⟩, True.intro⟩, step382883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218604 : Forces 13 101 12 [1,5,0,9,0,4,3,11,0,0,8,2] [] Required := by
  refine splitGap ?_ step311702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311703⟩, True.intro⟩, step311704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311705⟩, step311706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218605 : Forces 13 101 12 [1,5,0,9,0,4,3,0,11,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step311707 : Forces 13 101 13 [1,5,0,9,0,4,3,0,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step311708 : Forces 13 101 13 [1,5,12,9,0,4,3,0,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311709 : Forces 13 101 13 [1,5,0,9,12,4,3,0,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step311710 : Forces 13 101 13 [1,5,0,9,0,4,3,12,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step311711 : Forces 13 101 13 [1,5,0,9,0,4,3,0,12,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step218606 : Forces 13 101 12 [1,5,0,9,0,4,3,0,0,11,8,2] [] Required := by
  refine splitGap ?_ step311707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311708⟩, True.intro⟩, step311709⟩, True.intro⟩, True.intro⟩, step311710⟩, step311711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140968 : Forces 13 101 11 [1,5,0,9,0,4,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step218601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218602⟩, True.intro⟩, step218603⟩, True.intro⟩, True.intro⟩, step218604⟩, step218605⟩, step218606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80299 : Forces 13 101 10 [1,5,0,9,0,4,3,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140968
  decide +kernel

theorem step80300 : Forces 13 101 10 [1,5,0,0,9,4,3,0,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e250610828f2c418820c2),(1,p 0x19551210710830b1c318818c2)] ?_
  decide +kernel

theorem step80301 : Forces 13 101 10 [1,5,0,0,0,4,3,9,0,0,8,2] [] Required := by
  refine priced 10002 [(952,p 0x32c94940949c4a4c44f24418820c2),(477,p 0x195494a04a4e3cd24418820c2),(476,p 0x324a523491c318818c2)] ?_
  decide +kernel

theorem step218607 : Forces 13 101 12 [1,5,0,0,0,4,3,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step311712 : Forces 13 101 13 [1,5,11,0,0,4,3,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step311713 : Forces 13 101 13 [1,5,11,12,0,4,3,0,9,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step311714 : Forces 13 101 13 [1,5,11,0,12,4,3,0,9,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step311715 : Forces 13 101 13 [1,5,11,0,0,4,3,12,9,0,8,2] [] Required := by
  refine priced 33 [(6,p 0x1929491e58841842082102),(2,p 0x1929491e2108),(1,p 0x294a1e2108)] ?_
  decide +kernel

theorem step382885 : Forces 13 101 14 [1,5,11,0,0,4,3,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step382886 : Forces 13 101 14 [1,5,11,13,0,4,3,0,9,12,8,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step382887 : Forces 13 101 14 [1,5,11,0,13,4,3,0,9,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step382888 : Forces 13 101 14 [1,5,11,0,0,4,3,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step311716 : Forces 13 101 13 [1,5,11,0,0,4,3,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step382885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382886⟩, step382887⟩, True.intro⟩, True.intro⟩, step382888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218608 : Forces 13 101 12 [1,5,11,0,0,4,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step311712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311713⟩, step311714⟩, True.intro⟩, True.intro⟩, step311715⟩, True.intro⟩, step311716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218609 : Forces 13 101 12 [1,5,0,11,0,4,3,0,9,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step311717 : Forces 13 101 13 [1,5,0,0,11,4,3,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step311718 : Forces 13 101 13 [1,5,12,0,11,4,3,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step311719 : Forces 13 101 13 [1,5,0,12,11,4,3,0,9,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x64c5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step311720 : Forces 13 101 13 [1,5,0,0,11,4,3,12,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step382889 : Forces 13 101 14 [1,5,0,0,11,4,3,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step382890 : Forces 13 101 14 [1,5,13,0,11,4,3,0,9,12,8,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step382891 : Forces 13 101 14 [1,5,0,13,11,4,3,0,9,12,8,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step382892 : Forces 13 101 14 [1,5,0,0,11,4,3,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step311721 : Forces 13 101 13 [1,5,0,0,11,4,3,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step382889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382890⟩, step382891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218610 : Forces 13 101 12 [1,5,0,0,11,4,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step311717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311718⟩, step311719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311720⟩, True.intro⟩, step311721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218611 : Forces 13 101 12 [1,5,0,0,0,4,3,11,9,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48a520528e44f24418820c2),(1,p 0x3252923cd24418820c2),(1,p 0x3252923cb24318818c2)] ?_
  decide +kernel

theorem step311722 : Forces 13 101 13 [1,5,0,0,0,4,3,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step382893 : Forces 13 101 14 [1,5,12,0,0,4,3,0,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step382894 : Forces 13 101 14 [1,5,12,13,0,4,3,0,9,11,8,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step382895 : Forces 13 101 14 [1,5,12,0,13,4,3,0,9,11,8,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step382896 : Forces 13 101 14 [1,5,12,0,0,4,3,13,9,11,8,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step311723 : Forces 13 101 13 [1,5,12,0,0,4,3,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step382893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382894⟩, step382895⟩, True.intro⟩, True.intro⟩, step382896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311724 : Forces 13 101 13 [1,5,0,12,0,4,3,0,9,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step311725 : Forces 13 101 13 [1,5,0,0,12,4,3,0,9,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311726 : Forces 13 101 13 [1,5,0,0,0,4,3,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step218612 : Forces 13 101 12 [1,5,0,0,0,4,3,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step311722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311723⟩, step311724⟩, step311725⟩, True.intro⟩, True.intro⟩, step311726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140969 : Forces 13 101 11 [1,5,0,0,0,4,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step218607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218608⟩, step218609⟩, step218610⟩, True.intro⟩, True.intro⟩, step218611⟩, True.intro⟩, step218612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80302 : Forces 13 101 10 [1,5,0,0,0,4,3,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140969
  decide +kernel

theorem step218613 : Forces 13 101 12 [1,5,0,0,0,4,3,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step218614 : Forces 13 101 12 [1,5,11,0,0,4,3,0,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step311727 : Forces 13 101 13 [1,5,0,11,0,4,3,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step311728 : Forces 13 101 13 [1,5,12,11,0,4,3,0,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311729 : Forces 13 101 13 [1,5,0,11,12,4,3,0,0,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311730 : Forces 13 101 13 [1,5,0,11,0,4,3,12,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step382897 : Forces 13 101 14 [1,5,0,11,0,4,3,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382898 : Forces 13 101 14 [1,5,13,11,0,4,3,0,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382899 : Forces 13 101 14 [1,5,0,11,13,4,3,0,12,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382900 : Forces 13 101 14 [1,5,0,11,0,4,3,13,12,9,8,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step311731 : Forces 13 101 13 [1,5,0,11,0,4,3,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step382897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382898⟩, True.intro⟩, step382899⟩, True.intro⟩, True.intro⟩, step382900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218615 : Forces 13 101 12 [1,5,0,11,0,4,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step311727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311728⟩, True.intro⟩, step311729⟩, True.intro⟩, True.intro⟩, step311730⟩, step311731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218616 : Forces 13 101 12 [1,5,0,0,11,4,3,0,0,9,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x551210710830b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step218617 : Forces 13 101 12 [1,5,0,0,0,4,3,11,0,9,8,2] [] Required := by
  refine priced 10 [(1,p 0xc94940a49c4a4c44f24418820c2),(1,p 0x4a523c91c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step311732 : Forces 13 101 13 [1,5,0,0,0,4,3,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step311733 : Forces 13 101 13 [1,5,12,0,0,4,3,0,11,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382901 : Forces 13 101 14 [1,5,0,12,0,4,3,0,11,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382902 : Forces 13 101 14 [1,5,13,12,0,4,3,0,11,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382903 : Forces 13 101 14 [1,5,0,12,13,4,3,0,11,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382904 : Forces 13 101 14 [1,5,0,12,0,4,3,13,11,9,8,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step311734 : Forces 13 101 13 [1,5,0,12,0,4,3,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step382901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382902⟩, True.intro⟩, step382903⟩, True.intro⟩, True.intro⟩, step382904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311735 : Forces 13 101 13 [1,5,0,0,12,4,3,0,11,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311736 : Forces 13 101 13 [1,5,0,0,0,4,3,12,11,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step218618 : Forces 13 101 12 [1,5,0,0,0,4,3,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step311732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311733⟩, step311734⟩, step311735⟩, True.intro⟩, True.intro⟩, step311736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140970 : Forces 13 101 11 [1,5,0,0,0,4,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step218613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218614⟩, step218615⟩, step218616⟩, True.intro⟩, True.intro⟩, step218617⟩, step218618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80303 : Forces 13 101 10 [1,5,0,0,0,4,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140970
  decide +kernel

theorem step38309 : Forces 13 101 9 [1,5,0,0,0,4,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step80297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80298⟩, step80299⟩, step80300⟩, True.intro⟩, True.intro⟩, step80301⟩, step80302⟩, step80303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7949 : Forces 13 101 7 [1,0,5,0,0,4,3,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f1483162882),(1,p 0x196594c941c420c3cd1083122082),(1,p 0x32ca6990838d14840e1882)] ?_
  decide +kernel

theorem step7950 : Forces 13 101 7 [1,6,5,0,0,4,3,0,0,0,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step7951 : Forces 13 101 7 [1,0,5,6,0,4,3,0,0,0,0,2] [] Required := by
  refine priced 9996 [(225,p 0xcb2cb2620e310626414820a31e3882),(41,p 0xcb2ca64a0e21061e394818a3122082),(902,p 0x659653250710830f18a4122082),(41,p 0x659553250710830f18a4122082),(225,p 0x6594d1210710830d14a40e1882),(123,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7952 : Forces 13 101 7 [1,0,5,0,6,4,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7953 : Forces 13 101 7 [1,0,5,0,0,4,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7954 : Forces 13 101 7 [1,0,5,0,0,4,3,0,6,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2629254941c4a0c44f1883122082),(882,p 0xcb262924c941c4a0c3cd1483122082),(589,p 0xcb252924c841c420c3c910830e1882),(294,p 0x32529414a50a1082)] ?_
  decide +kernel

theorem step7955 : Forces 13 101 7 [1,0,5,0,0,4,3,0,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step80304 : Forces 13 101 10 [1,0,5,0,0,4,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step80305 : Forces 13 101 10 [1,9,5,0,0,4,3,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32ca64a0e25061e68a41842082102),(1,p 0xca689083884187922106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step80306 : Forces 13 101 10 [1,0,5,9,0,4,3,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x32caa4a0e25061e394818a3122082),(1,p 0x32ca64a0e25061e314814a3122082),(1,p 0x65344841c420c18a50e1882)] ?_
  decide +kernel

theorem step80307 : Forces 13 101 10 [1,0,5,0,9,4,3,0,0,0,6,2] [] Required := by
  refine priced 10002 [(667,p 0x32ca64a0e250610828f1883122082),(166,p 0x19653210710830b10830e1882),(1167,p 0x19553210710830b10830e1882),(333,p 0x1525290a1082)] ?_
  decide +kernel

theorem step80308 : Forces 13 101 10 [1,0,5,0,0,4,3,9,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x32c98940c49c624c55320831e3882),(252,p 0x32c98940c49c624c4d120831a3082),(1263,p 0xca64a5034910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step140971 : Forces 13 101 11 [1,0,5,0,0,4,3,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step311737 : Forces 13 101 13 [1,10,5,0,0,4,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step311738 : Forces 13 101 13 [1,10,5,12,0,4,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c62903146),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step311739 : Forces 13 101 13 [1,10,5,0,12,4,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step311740 : Forces 13 101 13 [1,10,5,0,0,4,3,12,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step311741 : Forces 13 101 13 [1,10,5,0,0,4,3,0,9,12,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x264a0e25061e68a41842082102),(741,p 0x99083884187922106),(370,p 0x84207922106)] ?_
  decide +kernel

theorem step218619 : Forces 13 101 12 [1,10,5,0,0,4,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step311737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311738⟩, step311739⟩, True.intro⟩, True.intro⟩, step311740⟩, True.intro⟩, step311741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140972 : Forces 13 101 11 [1,10,5,0,0,4,3,0,9,0,6,2] [] Required := by
  refine advance 0 2 ?_ step218619
  decide +kernel

theorem step140973 : Forces 13 101 11 [1,0,5,10,0,4,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step140974 : Forces 13 101 11 [1,0,5,0,10,4,3,0,9,0,6,2] [] Required := by
  refine priced 80 [(2,p 0x19314932620e31061482911c831e3882),(4,p 0x1931492a4a0e250610828f1883122082),(5,p 0x64a524890838910830e1882)] ?_
  decide +kernel

theorem step140975 : Forces 13 101 11 [1,0,5,0,0,4,3,10,9,0,6,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step140976 : Forces 13 101 11 [1,0,5,0,0,4,3,0,9,10,6,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step80309 : Forces 13 101 10 [1,0,5,0,0,4,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step140971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140972⟩, True.intro⟩, step140973⟩, step140974⟩, True.intro⟩, True.intro⟩, step140975⟩, True.intro⟩, step140976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80310 : Forces 13 101 10 [1,0,5,0,0,4,3,0,0,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1954941c4a0c44f1883122082),(238,p 0x1954941c4a0c3cd1083122082),(476,p 0x194c941c420c3cd1083122082),(715,p 0x1544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step38310 : Forces 13 101 9 [1,0,5,0,0,4,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step80304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80305⟩, True.intro⟩, step80306⟩, step80307⟩, True.intro⟩, True.intro⟩, step80308⟩, step80309⟩, step80310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17194 : Forces 13 101 8 [1,0,5,0,0,4,3,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38310
  decide +kernel

theorem step7956 : Forces 13 101 7 [1,0,5,0,0,4,3,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step17194
  decide +kernel

theorem step3082 : Forces 13 101 6 [1,0,5,0,0,4,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7950⟩, True.intro⟩, step7951⟩, step7952⟩, True.intro⟩, True.intro⟩, step7953⟩, step7954⟩, step7955⟩, step7956⟩, True.intro⟩
  decide +kernel

theorem step3083 : Forces 13 101 6 [1,0,0,5,0,4,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x1965954941c4a0c4472905922082),(715,p 0x196594c941c420c3c72904922082),(714,p 0xc94a50842038a1082)] ?_
  decide +kernel

theorem step3084 : Forces 13 101 6 [1,0,0,0,5,4,3,0,0,0,0,2] [] Required := by
  refine priced 10008 [(455,p 0x1965964c41c5a0c29052279e3882),(606,p 0x6594d321071638e1882),(1060,p 0x65525291238a1082)] ?_
  decide +kernel

theorem step3085 : Forces 13 101 6 [1,0,0,0,0,4,3,5,0,0,0,2] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3086 : Forces 13 101 6 [1,0,0,0,0,4,3,0,5,0,0,2] [] Required := by
  refine priced 9998 [(156,p 0x1964c524c98838c418aa279e3882),(313,p 0x1964c524a92838941879e5922082),(156,p 0x1964c524a92838941879e4922082),(625,p 0x1964c524992838941879a4922082),(469,p 0xc94a50529438a1082),(312,p 0x18b58529438a1082)] ?_
  decide +kernel

theorem step7957 : Forces 13 101 7 [1,0,0,0,0,4,3,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92838941889e5962882),(1,p 0x19316a32992838841879a4922082),(1,p 0xc98b5134c841c69638e1882)] ?_
  decide +kernel

theorem step7958 : Forces 13 101 7 [1,6,0,0,0,4,3,0,0,5,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step7959 : Forces 13 101 7 [1,0,6,0,0,4,3,0,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step7960 : Forces 13 101 7 [1,0,0,6,0,4,3,0,0,5,0,2] [] Required := by
  refine priced 10000 [(588,p 0xc98b51954a41c4a0c4472905922082),(588,p 0xc98b5194c941c420c3c72904922082),(295,p 0xc98b51544841c420c3c529048e1882),(294,p 0x3262d4551210710830629448e1882),(294,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7961 : Forces 13 101 7 [1,0,0,0,6,4,3,0,0,5,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step7962 : Forces 13 101 7 [1,0,0,0,0,4,3,6,0,5,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step7963 : Forces 13 101 7 [1,0,0,0,0,4,3,0,6,5,0,2] [] Required := by
  refine priced 10001 [(191,p 0xc98b50c5a4c98838c418aa279e3882),(319,p 0xc98b50c5a4a94838941879e4922082),(700,p 0xc98b50c5a4992838841879a4922082),(319,p 0x19316a16b48842079238e1882),(159,p 0xa1082)] ?_
  decide +kernel

theorem step7964 : Forces 13 101 7 [1,0,0,0,0,4,3,0,0,5,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x32890838841879648e1882),(1666,p 0x2a890838841869248a1082),(1667,p 0x2108)] ?_
  decide +kernel

theorem step3087 : Forces 13 101 6 [1,0,0,0,0,4,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7958⟩, step7959⟩, step7960⟩, step7961⟩, True.intro⟩, True.intro⟩, step7962⟩, step7963⟩, True.intro⟩, step7964⟩, True.intro⟩
  decide +kernel

theorem step3088 : Forces 13 101 6 [1,0,0,0,0,4,3,0,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step3089 : Forces 13 101 6 [1,0,0,0,0,0,3,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2625025272689e5962882),(1,p 0x32cb24a5025272279a4922082),(1,p 0x1965325281e69638e1882)] ?_
  decide +kernel

theorem step38311 : Forces 13 101 9 [1,5,0,0,0,0,3,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step38312 : Forces 13 101 9 [1,5,8,0,0,0,3,4,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0xcb2a94940a49c8a258a41842082102),(2,p 0x195494a46962108)] ?_
  decide +kernel

end Pure13L101
