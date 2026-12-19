import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44507 : Forces 13 101 9 [2,1,0,0,5,7,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44508 : Forces 13 101 9 [2,1,8,0,5,7,0,0,0,0,6,4] [] Required := by
  refine priced 9999 [(588,p 0x32cb2990730839468c41862083102),(883,p 0x174d13c73982108),(2058,p 0x154d13c73982108),(883,p 0xaa64210)] ?_
  decide +kernel

theorem step44509 : Forces 13 101 9 [2,1,0,8,5,7,0,0,0,0,6,4] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step91721 : Forces 13 101 10 [2,1,0,0,5,7,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step91722 : Forces 13 101 10 [2,1,9,0,5,7,8,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91723 : Forces 13 101 10 [2,1,0,9,5,7,8,0,0,0,6,4] [] Required := by
  refine priced 10003 [(556,p 0x196592907128308414420834618830c2),(555,p 0x6594c941c420c24418820c2),(556,p 0xba64210)] ?_
  decide +kernel

theorem step91724 : Forces 13 101 10 [2,1,0,0,5,7,8,9,0,0,6,4] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236957 : Forces 13 101 12 [2,1,0,0,5,7,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236958 : Forces 13 101 12 [2,1,11,0,5,7,8,0,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step236959 : Forces 13 101 12 [2,1,0,11,5,7,8,0,9,0,6,4] [] Required := by
  refine priced 9997 [(476,p 0xc98a4992907128309414420834618830c2),(476,p 0x64c524a928389418420a2c518828c2),(1905,p 0x5294)] ?_
  decide +kernel

theorem step236960 : Forces 13 101 12 [2,1,0,0,5,7,8,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step236961 : Forces 13 101 12 [2,1,0,0,5,7,8,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step155139 : Forces 13 101 11 [2,1,0,0,5,7,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step236957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236958⟩, step236959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236960⟩, True.intro⟩, step236961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91725 : Forces 13 101 10 [2,1,0,0,5,7,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155139
  decide +kernel

theorem step91726 : Forces 13 101 10 [2,1,0,0,5,7,8,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step44510 : Forces 13 101 9 [2,1,0,0,5,7,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step91721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91722⟩, step91723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91724⟩, step91725⟩, step91726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91727 : Forces 13 101 10 [2,1,0,0,5,7,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91728 : Forces 13 101 10 [2,1,9,0,5,7,0,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91729 : Forces 13 101 10 [2,1,0,9,5,7,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91730 : Forces 13 101 10 [2,1,0,0,5,7,9,8,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32a92940b1c318818c2)] ?_
  decide +kernel

theorem step236962 : Forces 13 101 12 [2,1,0,0,5,7,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236963 : Forces 13 101 12 [2,1,11,0,5,7,0,8,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step236964 : Forces 13 101 12 [2,1,0,11,5,7,0,8,9,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step395715 : Forces 13 101 14 [2,1,0,0,5,7,11,8,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step395716 : Forces 13 101 14 [2,1,13,0,5,7,11,8,9,0,6,4] [] Required := by
  refine priced 9998 [(714,p 0x19314918a40a51c78c41862082902),(1429,p 0xb5282108)] ?_
  decide +kernel

theorem step395717 : Forces 13 101 14 [2,1,0,13,5,7,11,8,9,0,6,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step395718 : Forces 13 101 14 [2,1,0,0,5,7,11,8,9,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step332477 : Forces 13 101 13 [2,1,0,0,5,7,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step395715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395716⟩, step395717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236965 : Forces 13 101 12 [2,1,0,0,5,7,11,8,9,0,6,4] [] Required := by
  refine advance 4 6 ?_ step332477
  decide +kernel

theorem step236966 : Forces 13 101 12 [2,1,0,0,5,7,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155140 : Forces 13 101 11 [2,1,0,0,5,7,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step236962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236963⟩, step236964⟩, True.intro⟩, True.intro⟩, step236965⟩, True.intro⟩, True.intro⟩, step236966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91731 : Forces 13 101 10 [2,1,0,0,5,7,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155140
  decide +kernel

theorem step236967 : Forces 13 101 12 [2,1,0,0,5,7,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step236968 : Forces 13 101 12 [2,1,11,0,5,7,0,8,0,9,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step236969 : Forces 13 101 12 [2,1,0,11,5,7,0,8,0,9,6,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step236970 : Forces 13 101 12 [2,1,0,0,5,7,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step236971 : Forces 13 101 12 [2,1,0,0,5,7,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step155141 : Forces 13 101 11 [2,1,0,0,5,7,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step236967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236968⟩, step236969⟩, True.intro⟩, True.intro⟩, step236970⟩, True.intro⟩, step236971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91732 : Forces 13 101 10 [2,1,0,0,5,7,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155141
  decide +kernel

theorem step44511 : Forces 13 101 9 [2,1,0,0,5,7,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step91727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91728⟩, step91729⟩, True.intro⟩, True.intro⟩, step91730⟩, True.intro⟩, step91731⟩, step91732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91733 : Forces 13 101 10 [2,1,0,0,5,7,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91734 : Forces 13 101 10 [2,1,9,0,5,7,0,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91735 : Forces 13 101 10 [2,1,0,9,5,7,0,0,8,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839439c834618830c2),(834,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step236972 : Forces 13 101 12 [2,1,0,0,5,7,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236973 : Forces 13 101 12 [2,1,11,0,5,7,9,0,8,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step236974 : Forces 13 101 12 [2,1,0,11,5,7,9,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step395719 : Forces 13 101 14 [2,1,0,0,5,7,9,11,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step395720 : Forces 13 101 14 [2,1,13,0,5,7,9,11,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step395721 : Forces 13 101 14 [2,1,0,13,5,7,9,11,8,0,6,4] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step395722 : Forces 13 101 14 [2,1,0,0,5,7,9,11,8,13,6,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step332478 : Forces 13 101 13 [2,1,0,0,5,7,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step395719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395720⟩, step395721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236975 : Forces 13 101 12 [2,1,0,0,5,7,9,11,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step332478
  decide +kernel

theorem step236976 : Forces 13 101 12 [2,1,0,0,5,7,9,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155142 : Forces 13 101 11 [2,1,0,0,5,7,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step236972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236973⟩, step236974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236975⟩, True.intro⟩, step236976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91736 : Forces 13 101 10 [2,1,0,0,5,7,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155142
  decide +kernel

theorem step236977 : Forces 13 101 12 [2,1,0,0,5,7,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236978 : Forces 13 101 12 [2,1,11,0,5,7,0,9,8,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step236979 : Forces 13 101 12 [2,1,0,11,5,7,0,9,8,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step395723 : Forces 13 101 14 [2,1,0,0,5,7,11,9,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443189 : Forces 13 101 16 [2,1,13,0,5,7,11,9,8,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443190 : Forces 13 101 16 [2,1,13,15,5,7,11,9,8,0,6,4] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step443191 : Forces 13 101 16 [2,1,13,0,5,7,11,9,8,15,6,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step428979 : Forces 13 101 15 [2,1,13,0,5,7,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step443189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395724 : Forces 13 101 14 [2,1,13,0,5,7,11,9,8,0,6,4] [] Required := by
  refine advance 1 3 ?_ step428979
  decide +kernel

theorem step395725 : Forces 13 101 14 [2,1,0,13,5,7,11,9,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step395726 : Forces 13 101 14 [2,1,0,0,5,7,11,9,8,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step332479 : Forces 13 101 13 [2,1,0,0,5,7,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step395723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395724⟩, step395725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236980 : Forces 13 101 12 [2,1,0,0,5,7,11,9,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step332479
  decide +kernel

theorem step236981 : Forces 13 101 12 [2,1,0,0,5,7,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155143 : Forces 13 101 11 [2,1,0,0,5,7,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step236977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236978⟩, step236979⟩, True.intro⟩, True.intro⟩, step236980⟩, True.intro⟩, True.intro⟩, step236981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91737 : Forces 13 101 10 [2,1,0,0,5,7,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155143
  decide +kernel

theorem step91738 : Forces 13 101 10 [2,1,0,0,5,7,0,0,8,9,6,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step44512 : Forces 13 101 9 [2,1,0,0,5,7,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step91733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91734⟩, step91735⟩, True.intro⟩, True.intro⟩, step91736⟩, step91737⟩, True.intro⟩, step91738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91739 : Forces 13 101 10 [2,1,0,0,5,7,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step91740 : Forces 13 101 10 [2,1,9,0,5,7,0,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91741 : Forces 13 101 10 [2,1,0,9,5,7,0,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step91742 : Forces 13 101 10 [2,1,0,0,5,7,9,0,0,8,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step236982 : Forces 13 101 12 [2,1,0,0,5,7,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step236983 : Forces 13 101 12 [2,1,11,0,5,7,0,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395727 : Forces 13 101 14 [2,1,0,11,5,7,0,9,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395728 : Forces 13 101 14 [2,1,13,11,5,7,0,9,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443192 : Forces 13 101 16 [2,1,0,11,5,7,13,9,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443193 : Forces 13 101 16 [2,1,15,11,5,7,13,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443194 : Forces 13 101 16 [2,1,0,11,5,7,13,9,15,8,6,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step428980 : Forces 13 101 15 [2,1,0,11,5,7,13,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step443192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395729 : Forces 13 101 14 [2,1,0,11,5,7,13,9,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step428980
  decide +kernel

theorem step443195 : Forces 13 101 16 [2,1,0,11,5,7,0,9,13,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step443196 : Forces 13 101 16 [2,1,15,11,5,7,0,9,13,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443197 : Forces 13 101 16 [2,1,0,11,5,7,15,9,13,8,6,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step428981 : Forces 13 101 15 [2,1,0,11,5,7,0,9,13,8,6,4] [] Required := by
  refine splitGap ?_ step443195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395730 : Forces 13 101 14 [2,1,0,11,5,7,0,9,13,8,6,4] [] Required := by
  refine advance 9 11 ?_ step428981
  decide +kernel

theorem step332480 : Forces 13 101 13 [2,1,0,11,5,7,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step395727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395729⟩, True.intro⟩, step395730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236984 : Forces 13 101 12 [2,1,0,11,5,7,0,9,0,8,6,4] [] Required := by
  refine advance 4 6 ?_ step332480
  decide +kernel

theorem step236985 : Forces 13 101 12 [2,1,0,0,5,7,11,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step395731 : Forces 13 101 14 [2,1,0,0,5,7,0,9,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step395732 : Forces 13 101 14 [2,1,13,0,5,7,0,9,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395733 : Forces 13 101 14 [2,1,0,13,5,7,0,9,11,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step395734 : Forces 13 101 14 [2,1,0,0,5,7,13,9,11,8,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step332481 : Forces 13 101 13 [2,1,0,0,5,7,0,9,11,8,6,4] [] Required := by
  refine splitGap ?_ step395731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395732⟩, step395733⟩, True.intro⟩, True.intro⟩, step395734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236986 : Forces 13 101 12 [2,1,0,0,5,7,0,9,11,8,6,4] [] Required := by
  refine advance 4 6 ?_ step332481
  decide +kernel

theorem step155144 : Forces 13 101 11 [2,1,0,0,5,7,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step236982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236983⟩, step236984⟩, True.intro⟩, True.intro⟩, step236985⟩, True.intro⟩, step236986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91743 : Forces 13 101 10 [2,1,0,0,5,7,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155144
  decide +kernel

theorem step91744 : Forces 13 101 10 [2,1,0,0,5,7,0,0,9,8,6,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step44513 : Forces 13 101 9 [2,1,0,0,5,7,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step91739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91740⟩, step91741⟩, True.intro⟩, True.intro⟩, step91742⟩, step91743⟩, step91744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19787 : Forces 13 101 8 [2,1,0,0,5,7,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44508⟩, step44509⟩, True.intro⟩, True.intro⟩, step44510⟩, step44511⟩, step44512⟩, step44513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44514 : Forces 13 101 9 [2,1,0,0,5,0,7,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44515 : Forces 13 101 9 [2,1,8,0,5,0,7,0,0,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x32caa520e44831478a41852082902),(555,p 0x32ba64a0e44731458a41852082902),(2778,p 0x154c8420318c)] ?_
  decide +kernel

theorem step44516 : Forces 13 101 9 [2,1,0,8,5,0,7,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x32cae4a0e44831439882c518828c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step91745 : Forces 13 101 10 [2,1,0,0,5,8,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step91746 : Forces 13 101 10 [2,1,9,0,5,8,7,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91747 : Forces 13 101 10 [2,1,0,9,5,8,7,0,0,0,6,4] [] Required := by
  refine priced 9999 [(333,p 0x196592907128309414420834618830c2),(667,p 0xcb2a928388418420a2c518828c2),(1000,p 0xba64210)] ?_
  decide +kernel

theorem step91748 : Forces 13 101 10 [2,1,0,0,5,8,7,9,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32a92940b1c318818c2)] ?_
  decide +kernel

theorem step236987 : Forces 13 101 12 [2,1,0,0,5,8,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236988 : Forces 13 101 12 [2,1,11,0,5,8,7,0,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step332482 : Forces 13 101 13 [2,1,0,11,5,8,7,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332483 : Forces 13 101 13 [2,1,12,11,5,8,7,0,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step332484 : Forces 13 101 13 [2,1,0,11,5,8,7,12,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332485 : Forces 13 101 13 [2,1,0,11,5,8,7,0,9,12,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step236989 : Forces 13 101 12 [2,1,0,11,5,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step332482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332484⟩, True.intro⟩, step332485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236990 : Forces 13 101 12 [2,1,0,0,5,8,7,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step236991 : Forces 13 101 12 [2,1,0,0,5,8,7,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step155145 : Forces 13 101 11 [2,1,0,0,5,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step236987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236988⟩, step236989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236990⟩, True.intro⟩, step236991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91749 : Forces 13 101 10 [2,1,0,0,5,8,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155145
  decide +kernel

theorem step91750 : Forces 13 101 10 [2,1,0,0,5,8,7,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step44517 : Forces 13 101 9 [2,1,0,0,5,8,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step91745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91746⟩, step91747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91748⟩, step91749⟩, step91750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91751 : Forces 13 101 10 [2,1,0,0,5,0,7,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91752 : Forces 13 101 10 [2,1,9,0,5,0,7,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91753 : Forces 13 101 10 [2,1,0,9,5,0,7,8,0,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step91754 : Forces 13 101 10 [2,1,0,0,5,9,7,8,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236992 : Forces 13 101 12 [2,1,0,0,5,0,7,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395735 : Forces 13 101 14 [2,1,11,0,5,0,7,8,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395736 : Forces 13 101 14 [2,1,11,13,5,0,7,8,9,0,6,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step395737 : Forces 13 101 14 [2,1,11,0,5,13,7,8,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step395738 : Forces 13 101 14 [2,1,11,0,5,0,7,8,9,13,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step332486 : Forces 13 101 13 [2,1,11,0,5,0,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step395735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395736⟩, True.intro⟩, step395737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236993 : Forces 13 101 12 [2,1,11,0,5,0,7,8,9,0,6,4] [] Required := by
  refine advance 1 3 ?_ step332486
  decide +kernel

theorem step236994 : Forces 13 101 12 [2,1,0,11,5,0,7,8,9,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step236995 : Forces 13 101 12 [2,1,0,0,5,11,7,8,9,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0x326292314816a38f2c518828c2),(476,p 0x3262922d4814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step236996 : Forces 13 101 12 [2,1,0,0,5,0,7,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155146 : Forces 13 101 11 [2,1,0,0,5,0,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step236992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236993⟩, step236994⟩, True.intro⟩, step236995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91755 : Forces 13 101 10 [2,1,0,0,5,0,7,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155146
  decide +kernel

theorem step91756 : Forces 13 101 10 [2,1,0,0,5,0,7,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44518 : Forces 13 101 9 [2,1,0,0,5,0,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step91751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91752⟩, step91753⟩, True.intro⟩, step91754⟩, True.intro⟩, True.intro⟩, step91755⟩, step91756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91757 : Forces 13 101 10 [2,1,0,0,5,0,7,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91758 : Forces 13 101 10 [2,1,9,0,5,0,7,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step236997 : Forces 13 101 12 [2,1,0,9,5,0,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236998 : Forces 13 101 12 [2,1,11,9,5,0,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step236999 : Forces 13 101 12 [2,1,0,9,5,11,7,0,8,0,6,4] [] Required := by
  refine priced 10000 [(741,p 0x64c524b948389418420a2c518828c2),(370,p 0x64c524a928388418420a2c518828c2)] ?_
  decide +kernel

theorem step237000 : Forces 13 101 12 [2,1,0,9,5,0,7,11,8,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332487 : Forces 13 101 13 [2,1,0,9,5,0,7,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332488 : Forces 13 101 13 [2,1,12,9,5,0,7,0,8,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step332489 : Forces 13 101 13 [2,1,0,9,5,12,7,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step332490 : Forces 13 101 13 [2,1,0,9,5,0,7,12,8,11,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step237001 : Forces 13 101 12 [2,1,0,9,5,0,7,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step332487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332488⟩, True.intro⟩, True.intro⟩, step332489⟩, True.intro⟩, step332490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155147 : Forces 13 101 11 [2,1,0,9,5,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step236997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236998⟩, True.intro⟩, True.intro⟩, step236999⟩, True.intro⟩, step237000⟩, True.intro⟩, step237001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91759 : Forces 13 101 10 [2,1,0,9,5,0,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155147
  decide +kernel

theorem step237002 : Forces 13 101 12 [2,1,0,0,5,9,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237003 : Forces 13 101 12 [2,1,11,0,5,9,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step237004 : Forces 13 101 12 [2,1,0,11,5,9,7,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step332491 : Forces 13 101 13 [2,1,0,0,5,9,7,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332492 : Forces 13 101 13 [2,1,12,0,5,9,7,11,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step332493 : Forces 13 101 13 [2,1,0,12,5,9,7,11,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332494 : Forces 13 101 13 [2,1,0,0,5,9,7,11,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step237005 : Forces 13 101 12 [2,1,0,0,5,9,7,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step332491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332492⟩, step332493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237006 : Forces 13 101 12 [2,1,0,0,5,9,7,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155148 : Forces 13 101 11 [2,1,0,0,5,9,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237003⟩, step237004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237005⟩, True.intro⟩, step237006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91760 : Forces 13 101 10 [2,1,0,0,5,9,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155148
  decide +kernel

theorem step237007 : Forces 13 101 12 [2,1,0,0,5,0,7,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395739 : Forces 13 101 14 [2,1,11,0,5,0,7,9,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395740 : Forces 13 101 14 [2,1,11,13,5,0,7,9,8,0,6,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step443198 : Forces 13 101 16 [2,1,11,0,5,13,7,9,8,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443199 : Forces 13 101 16 [2,1,11,15,5,13,7,9,8,0,6,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step443200 : Forces 13 101 16 [2,1,11,0,5,13,7,9,8,15,6,4] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step428982 : Forces 13 101 15 [2,1,11,0,5,13,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step443198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395741 : Forces 13 101 14 [2,1,11,0,5,13,7,9,8,0,6,4] [] Required := by
  refine advance 0 3 ?_ step428982
  decide +kernel

theorem step395742 : Forces 13 101 14 [2,1,11,0,5,0,7,9,8,13,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step332495 : Forces 13 101 13 [2,1,11,0,5,0,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step395739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395740⟩, True.intro⟩, step395741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237008 : Forces 13 101 12 [2,1,11,0,5,0,7,9,8,0,6,4] [] Required := by
  refine advance 1 3 ?_ step332495
  decide +kernel

theorem step237009 : Forces 13 101 12 [2,1,0,11,5,0,7,9,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237010 : Forces 13 101 12 [2,1,0,0,5,11,7,9,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237011 : Forces 13 101 12 [2,1,0,0,5,0,7,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155149 : Forces 13 101 11 [2,1,0,0,5,0,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step237007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237008⟩, step237009⟩, True.intro⟩, step237010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91761 : Forces 13 101 10 [2,1,0,0,5,0,7,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155149
  decide +kernel

theorem step237012 : Forces 13 101 12 [2,1,0,0,5,0,7,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step237013 : Forces 13 101 12 [2,1,11,0,5,0,7,0,8,9,6,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step332496 : Forces 13 101 13 [2,1,0,11,5,0,7,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332497 : Forces 13 101 13 [2,1,12,11,5,0,7,0,8,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332498 : Forces 13 101 13 [2,1,0,11,5,12,7,0,8,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step332499 : Forces 13 101 13 [2,1,0,11,5,0,7,12,8,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step237014 : Forces 13 101 12 [2,1,0,11,5,0,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step332496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332497⟩, True.intro⟩, True.intro⟩, step332498⟩, True.intro⟩, step332499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237015 : Forces 13 101 12 [2,1,0,0,5,11,7,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step237016 : Forces 13 101 12 [2,1,0,0,5,0,7,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step155150 : Forces 13 101 11 [2,1,0,0,5,0,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step237012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237013⟩, step237014⟩, True.intro⟩, step237015⟩, True.intro⟩, step237016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91762 : Forces 13 101 10 [2,1,0,0,5,0,7,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155150
  decide +kernel

theorem step44519 : Forces 13 101 9 [2,1,0,0,5,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step91757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91758⟩, step91759⟩, True.intro⟩, step91760⟩, True.intro⟩, step91761⟩, True.intro⟩, step91762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91763 : Forces 13 101 10 [2,1,0,0,5,0,7,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91764 : Forces 13 101 10 [2,1,9,0,5,0,7,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91765 : Forces 13 101 10 [2,1,0,9,5,0,7,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step91766 : Forces 13 101 10 [2,1,0,0,5,9,7,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step237017 : Forces 13 101 12 [2,1,0,0,5,0,7,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237018 : Forces 13 101 12 [2,1,11,0,5,0,7,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237019 : Forces 13 101 12 [2,1,0,11,5,0,7,9,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237020 : Forces 13 101 12 [2,1,0,0,5,11,7,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237021 : Forces 13 101 12 [2,1,0,0,5,0,7,9,11,8,6,4] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155151 : Forces 13 101 11 [2,1,0,0,5,0,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step237017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237018⟩, step237019⟩, True.intro⟩, step237020⟩, True.intro⟩, True.intro⟩, step237021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91767 : Forces 13 101 10 [2,1,0,0,5,0,7,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155151
  decide +kernel

theorem step237022 : Forces 13 101 12 [2,1,0,0,5,0,7,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step237023 : Forces 13 101 12 [2,1,11,0,5,0,7,0,9,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step332500 : Forces 13 101 13 [2,1,0,11,5,0,7,0,9,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332501 : Forces 13 101 13 [2,1,12,11,5,0,7,0,9,8,6,4] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step332502 : Forces 13 101 13 [2,1,0,11,5,12,7,0,9,8,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step332503 : Forces 13 101 13 [2,1,0,11,5,0,7,12,9,8,6,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237024 : Forces 13 101 12 [2,1,0,11,5,0,7,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step332500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332501⟩, True.intro⟩, True.intro⟩, step332502⟩, True.intro⟩, step332503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237025 : Forces 13 101 12 [2,1,0,0,5,11,7,0,9,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237026 : Forces 13 101 12 [2,1,0,0,5,0,7,11,9,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step155152 : Forces 13 101 11 [2,1,0,0,5,0,7,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step237022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237023⟩, step237024⟩, True.intro⟩, step237025⟩, True.intro⟩, step237026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91768 : Forces 13 101 10 [2,1,0,0,5,0,7,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155152
  decide +kernel

theorem step44520 : Forces 13 101 9 [2,1,0,0,5,0,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step91763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91764⟩, step91765⟩, True.intro⟩, step91766⟩, True.intro⟩, step91767⟩, step91768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19788 : Forces 13 101 8 [2,1,0,0,5,0,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44515⟩, step44516⟩, True.intro⟩, step44517⟩, True.intro⟩, step44518⟩, step44519⟩, step44520⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
