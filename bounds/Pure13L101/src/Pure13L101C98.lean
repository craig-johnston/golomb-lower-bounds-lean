import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10725 : Forces 13 101 8 [1,2,0,0,5,6,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step10726 : Forces 13 101 8 [1,2,7,0,5,6,0,0,0,0,0,4] [] Required := by
  refine priced 5001 [(194,p 0xcb2cb2a92730839468c41862083102),(243,p 0xcb2cae990730839468c41862082902),(97,p 0x32baa89e39cc),(631,p 0x32aa689e39cc),(97,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step10727 : Forces 13 101 8 [1,2,0,7,5,6,0,0,0,0,0,4] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step10728 : Forces 13 101 8 [1,2,0,0,5,6,7,0,0,0,0,4] [] Required := by
  refine priced 10005 [(417,p 0xcb2cb25a0e29061282913c718838c2),(416,p 0x32caa990838d1c318818c2),(834,p 0x32caa990838b1c318818c2),(416,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step23208 : Forces 13 101 9 [1,2,0,0,5,6,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23209 : Forces 13 101 9 [1,2,8,0,5,6,0,7,0,0,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step23210 : Forces 13 101 9 [1,2,0,8,5,6,0,7,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23211 : Forces 13 101 9 [1,2,0,0,5,6,8,7,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23212 : Forces 13 101 9 [1,2,0,0,5,6,0,7,8,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step51858 : Forces 13 101 10 [1,2,0,0,5,6,0,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step51859 : Forces 13 101 10 [1,2,9,0,5,6,0,7,0,8,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step51860 : Forces 13 101 10 [1,2,0,9,5,6,0,7,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step51861 : Forces 13 101 10 [1,2,0,0,5,6,9,7,0,8,0,4] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step51862 : Forces 13 101 10 [1,2,0,0,5,6,0,7,9,8,0,4] [] Required := by
  refine priced 5001 [(263,p 0x3262d4316918b41728e614729134618830c2),(88,p 0x3262d4316918b41524e610728d34618830c2),(263,p 0x192d6a0e73891c318818c2)] ?_
  decide +kernel

theorem step102842 : Forces 13 101 11 [1,2,0,0,5,6,0,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step102843 : Forces 13 101 11 [1,2,10,0,5,6,0,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102844 : Forces 13 101 11 [1,2,0,10,5,6,0,7,0,8,9,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102845 : Forces 13 101 11 [1,2,0,0,5,6,10,7,0,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step102846 : Forces 13 101 11 [1,2,0,0,5,6,0,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51863 : Forces 13 101 10 [1,2,0,0,5,6,0,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step102842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102843⟩, step102844⟩, True.intro⟩, True.intro⟩, step102845⟩, True.intro⟩, step102846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23213 : Forces 13 101 9 [1,2,0,0,5,6,0,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step51858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51859⟩, step51860⟩, True.intro⟩, True.intro⟩, step51861⟩, True.intro⟩, step51862⟩, True.intro⟩, step51863⟩, True.intro⟩
  decide +kernel

theorem step51864 : Forces 13 101 10 [1,2,0,0,5,6,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step51865 : Forces 13 101 10 [1,2,9,0,5,6,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51866 : Forces 13 101 10 [1,2,0,9,5,6,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step51867 : Forces 13 101 10 [1,2,0,0,5,6,9,7,0,0,8,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step102847 : Forces 13 101 11 [1,2,0,0,5,6,0,7,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step102848 : Forces 13 101 11 [1,2,10,0,5,6,0,7,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102849 : Forces 13 101 11 [1,2,0,10,5,6,0,7,9,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step102850 : Forces 13 101 11 [1,2,0,0,5,6,10,7,9,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step350324 : Forces 13 101 14 [1,2,0,0,5,6,0,7,9,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step350325 : Forces 13 101 14 [1,2,13,0,5,6,0,7,9,10,8,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350326 : Forces 13 101 14 [1,2,0,13,5,6,0,7,9,10,8,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step350327 : Forces 13 101 14 [1,2,0,0,5,6,13,7,9,10,8,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step256376 : Forces 13 101 13 [1,2,0,0,5,6,0,7,9,10,8,4] [] Required := by
  refine splitGap ?_ step350324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350325⟩, step350326⟩, True.intro⟩, True.intro⟩, step350327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168900 : Forces 13 101 12 [1,2,0,0,5,6,0,7,9,10,8,4] [] Required := by
  refine advance 10 12 ?_ step256376
  decide +kernel

theorem step102851 : Forces 13 101 11 [1,2,0,0,5,6,0,7,9,10,8,4] [] Required := by
  refine advance 4 6 ?_ step168900
  decide +kernel

theorem step51868 : Forces 13 101 10 [1,2,0,0,5,6,0,7,9,0,8,4] [] Required := by
  refine splitGap ?_ step102847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102848⟩, step102849⟩, True.intro⟩, True.intro⟩, step102850⟩, True.intro⟩, True.intro⟩, step102851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102852 : Forces 13 101 11 [1,2,0,0,5,6,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step102853 : Forces 13 101 11 [1,2,10,0,5,6,0,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102854 : Forces 13 101 11 [1,2,0,10,5,6,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102855 : Forces 13 101 11 [1,2,0,0,5,6,10,7,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step102856 : Forces 13 101 11 [1,2,0,0,5,6,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51869 : Forces 13 101 10 [1,2,0,0,5,6,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step102852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102853⟩, step102854⟩, True.intro⟩, True.intro⟩, step102855⟩, True.intro⟩, step102856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23214 : Forces 13 101 9 [1,2,0,0,5,6,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step51864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51865⟩, step51866⟩, True.intro⟩, True.intro⟩, step51867⟩, True.intro⟩, step51868⟩, step51869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10729 : Forces 13 101 8 [1,2,0,0,5,6,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23209⟩, step23210⟩, True.intro⟩, True.intro⟩, step23211⟩, True.intro⟩, step23212⟩, step23213⟩, step23214⟩, True.intro⟩
  decide +kernel

theorem step23215 : Forces 13 101 9 [1,2,0,0,5,6,0,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step23216 : Forces 13 101 9 [1,2,8,0,5,6,0,0,7,0,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step23217 : Forces 13 101 9 [1,2,0,8,5,6,0,0,7,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step51870 : Forces 13 101 10 [1,2,0,0,5,6,8,0,7,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step51871 : Forces 13 101 10 [1,2,9,0,5,6,8,0,7,0,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step51872 : Forces 13 101 10 [1,2,0,9,5,6,8,0,7,0,0,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step51873 : Forces 13 101 10 [1,2,0,0,5,6,8,9,7,0,0,4] [] Required := by
  refine priced 10000 [(833,p 0x659314918a40f2c518828c2),(834,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step51874 : Forces 13 101 10 [1,2,0,0,5,6,8,0,7,9,0,4] [] Required := by
  refine priced 9999 [(360,p 0x3262d43169325a0e29061482913c718838c2),(811,p 0xc98b50b5a4990838d1c318818c2),(541,p 0x64c5a8990838b1c318818c2),(180,p 0x192d6a10840b1c318818c2)] ?_
  decide +kernel

theorem step102857 : Forces 13 101 11 [1,2,0,0,5,6,8,0,7,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step102858 : Forces 13 101 11 [1,2,10,0,5,6,8,0,7,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102859 : Forces 13 101 11 [1,2,0,10,5,6,8,0,7,0,9,4] [] Required := by
  refine priced 10001 [(526,p 0xc98a4992907128309414420834618830c2),(527,p 0x32629254941c420c2c418820c2),(1052,p 0x5294)] ?_
  decide +kernel

theorem step102860 : Forces 13 101 11 [1,2,0,0,5,6,8,10,7,0,9,4] [] Required := by
  refine priced 9999 [(476,p 0x326292314816a38f2c518828c2),(476,p 0x326292314814a38f2c518828c2),(477,p 0x91c318818c2)] ?_
  decide +kernel

theorem step102861 : Forces 13 101 11 [1,2,0,0,5,6,8,0,7,10,9,4] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step51875 : Forces 13 101 10 [1,2,0,0,5,6,8,0,7,0,9,4] [] Required := by
  refine splitGap ?_ step102857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102858⟩, step102859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102860⟩, True.intro⟩, step102861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23218 : Forces 13 101 9 [1,2,0,0,5,6,8,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step51870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51871⟩, step51872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51873⟩, True.intro⟩, step51874⟩, step51875⟩, True.intro⟩
  decide +kernel

theorem step23219 : Forces 13 101 9 [1,2,0,0,5,6,0,8,7,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step51876 : Forces 13 101 10 [1,2,0,0,5,6,0,0,7,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step51877 : Forces 13 101 10 [1,2,9,0,5,6,0,0,7,8,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step51878 : Forces 13 101 10 [1,2,0,9,5,6,0,0,7,8,0,4] [] Required := by
  refine priced 10000 [(333,p 0x3262d4316932a92730839439c834618830c2),(334,p 0x3262d4316932992730839439c82c518828c2),(333,p 0x3262d431692e992730839439c82c518828c2),(667,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step51879 : Forces 13 101 10 [1,2,0,0,5,6,9,0,7,8,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step51880 : Forces 13 101 10 [1,2,0,0,5,6,0,9,7,8,0,4] [] Required := by
  refine priced 5001 [(263,p 0x3262d4316918b41728e614729134618830c2),(88,p 0x3262d4316918b41524e610728d34618830c2),(263,p 0x192d6a0e73891c318818c2)] ?_
  decide +kernel

theorem step102862 : Forces 13 101 11 [1,2,0,0,5,6,0,0,7,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step102863 : Forces 13 101 11 [1,2,10,0,5,6,0,0,7,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102864 : Forces 13 101 11 [1,2,0,10,5,6,0,0,7,8,9,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102865 : Forces 13 101 11 [1,2,0,0,5,6,10,0,7,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step102866 : Forces 13 101 11 [1,2,0,0,5,6,0,10,7,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51881 : Forces 13 101 10 [1,2,0,0,5,6,0,0,7,8,9,4] [] Required := by
  refine splitGap ?_ step102862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102863⟩, step102864⟩, True.intro⟩, True.intro⟩, step102865⟩, step102866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23220 : Forces 13 101 9 [1,2,0,0,5,6,0,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step51876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51877⟩, step51878⟩, True.intro⟩, True.intro⟩, step51879⟩, step51880⟩, True.intro⟩, True.intro⟩, step51881⟩, True.intro⟩
  decide +kernel

theorem step51882 : Forces 13 101 10 [1,2,0,0,5,6,0,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step51883 : Forces 13 101 10 [1,2,9,0,5,6,0,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51884 : Forces 13 101 10 [1,2,0,9,5,6,0,0,7,0,8,4] [] Required := by
  refine priced 10002 [(667,p 0x19314932a92730939439c834618830c2),(666,p 0xc96a49344739839ca1c318818c2)] ?_
  decide +kernel

theorem step102867 : Forces 13 101 11 [1,2,0,0,5,6,9,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step102868 : Forces 13 101 11 [1,2,10,0,5,6,9,0,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102869 : Forces 13 101 11 [1,2,0,10,5,6,9,0,7,0,8,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step102870 : Forces 13 101 11 [1,2,0,0,5,6,9,10,7,0,8,4] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step102871 : Forces 13 101 11 [1,2,0,0,5,6,9,0,7,10,8,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step51885 : Forces 13 101 10 [1,2,0,0,5,6,9,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step102867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102868⟩, step102869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102870⟩, True.intro⟩, step102871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102872 : Forces 13 101 11 [1,2,0,0,5,6,0,9,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step102873 : Forces 13 101 11 [1,2,10,0,5,6,0,9,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102874 : Forces 13 101 11 [1,2,0,10,5,6,0,9,7,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step102875 : Forces 13 101 11 [1,2,0,0,5,6,10,9,7,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step350328 : Forces 13 101 14 [1,2,0,0,5,6,0,9,7,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step350329 : Forces 13 101 14 [1,2,13,0,5,6,0,9,7,10,8,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350330 : Forces 13 101 14 [1,2,0,13,5,6,0,9,7,10,8,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step350331 : Forces 13 101 14 [1,2,0,0,5,6,13,9,7,10,8,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step256377 : Forces 13 101 13 [1,2,0,0,5,6,0,9,7,10,8,4] [] Required := by
  refine splitGap ?_ step350328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350329⟩, step350330⟩, True.intro⟩, True.intro⟩, step350331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168901 : Forces 13 101 12 [1,2,0,0,5,6,0,9,7,10,8,4] [] Required := by
  refine advance 10 12 ?_ step256377
  decide +kernel

theorem step102876 : Forces 13 101 11 [1,2,0,0,5,6,0,9,7,10,8,4] [] Required := by
  refine advance 4 6 ?_ step168901
  decide +kernel

theorem step51886 : Forces 13 101 10 [1,2,0,0,5,6,0,9,7,0,8,4] [] Required := by
  refine splitGap ?_ step102872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102873⟩, step102874⟩, True.intro⟩, True.intro⟩, step102875⟩, True.intro⟩, True.intro⟩, step102876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102877 : Forces 13 101 11 [1,2,0,0,5,6,0,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step102878 : Forces 13 101 11 [1,2,10,0,5,6,0,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102879 : Forces 13 101 11 [1,2,0,10,5,6,0,0,7,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102880 : Forces 13 101 11 [1,2,0,0,5,6,10,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step102881 : Forces 13 101 11 [1,2,0,0,5,6,0,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51887 : Forces 13 101 10 [1,2,0,0,5,6,0,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step102877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102878⟩, step102879⟩, True.intro⟩, True.intro⟩, step102880⟩, step102881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23221 : Forces 13 101 9 [1,2,0,0,5,6,0,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step51882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51883⟩, step51884⟩, True.intro⟩, True.intro⟩, step51885⟩, step51886⟩, True.intro⟩, step51887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10730 : Forces 13 101 8 [1,2,0,0,5,6,0,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23216⟩, step23217⟩, True.intro⟩, True.intro⟩, step23218⟩, step23219⟩, True.intro⟩, step23220⟩, step23221⟩, True.intro⟩
  decide +kernel

theorem step23222 : Forces 13 101 9 [1,2,0,0,5,6,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step23223 : Forces 13 101 9 [1,2,8,0,5,6,0,0,0,7,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step23224 : Forces 13 101 9 [1,2,0,8,5,6,0,0,0,7,0,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5a8caea92730839439c834618830c2),(1667,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step23225 : Forces 13 101 9 [1,2,0,0,5,6,8,0,0,7,0,4] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cb25a0e29061282913c718838c2),(238,p 0x3262d45d3210710830d1c318818c2),(357,p 0x19316a2e990838d1c318818c2),(238,p 0x19316a2a990838d1c318818c2),(477,p 0x19316a2a990838b1c318818c2),(238,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step51888 : Forces 13 101 10 [1,2,0,0,5,6,0,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step51889 : Forces 13 101 10 [1,2,9,0,5,6,0,8,0,7,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step51890 : Forces 13 101 10 [1,2,0,9,5,6,0,8,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step51891 : Forces 13 101 10 [1,2,0,0,5,6,9,8,0,7,0,4] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step51892 : Forces 13 101 10 [1,2,0,0,5,6,0,8,9,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step102882 : Forces 13 101 11 [1,2,0,0,5,6,0,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step102883 : Forces 13 101 11 [1,2,10,0,5,6,0,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102884 : Forces 13 101 11 [1,2,0,10,5,6,0,8,0,7,9,4] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step102885 : Forces 13 101 11 [1,2,0,0,5,6,10,8,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step256378 : Forces 13 101 13 [1,2,0,0,5,6,0,8,10,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256379 : Forces 13 101 13 [1,2,12,0,5,6,0,8,10,7,9,4] [] Required := by
  refine priced 16 [(1,p 0x992730839468c41862083102),(4,p 0x3c73982108)] ?_
  decide +kernel

theorem step256380 : Forces 13 101 13 [1,2,0,12,5,6,0,8,10,7,9,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step256381 : Forces 13 101 13 [1,2,0,0,5,6,12,8,10,7,9,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step168902 : Forces 13 101 12 [1,2,0,0,5,6,0,8,10,7,9,4] [] Required := by
  refine splitGap ?_ step256378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256379⟩, step256380⟩, True.intro⟩, True.intro⟩, step256381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102886 : Forces 13 101 11 [1,2,0,0,5,6,0,8,10,7,9,4] [] Required := by
  refine advance 4 6 ?_ step168902
  decide +kernel

theorem step51893 : Forces 13 101 10 [1,2,0,0,5,6,0,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step102882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102883⟩, step102884⟩, True.intro⟩, True.intro⟩, step102885⟩, True.intro⟩, step102886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23226 : Forces 13 101 9 [1,2,0,0,5,6,0,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step51888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51889⟩, step51890⟩, True.intro⟩, True.intro⟩, step51891⟩, True.intro⟩, step51892⟩, True.intro⟩, step51893⟩, True.intro⟩
  decide +kernel

theorem step51894 : Forces 13 101 10 [1,2,0,0,5,6,0,0,8,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step51895 : Forces 13 101 10 [1,2,9,0,5,6,0,0,8,7,0,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step51896 : Forces 13 101 10 [1,2,0,9,5,6,0,0,8,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x3262d4316932a92730839439c834618830c2),(334,p 0x3262d4316932992730839439c82c518828c2),(333,p 0x3262d431692e992730839439c82c518828c2),(667,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step51897 : Forces 13 101 10 [1,2,0,0,5,6,9,0,8,7,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step51898 : Forces 13 101 10 [1,2,0,0,5,6,0,9,8,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step51899 : Forces 13 101 10 [1,2,0,0,5,6,0,0,8,7,9,4] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step23227 : Forces 13 101 9 [1,2,0,0,5,6,0,0,8,7,0,4] [] Required := by
  refine splitGap ?_ step51894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51895⟩, step51896⟩, True.intro⟩, True.intro⟩, step51897⟩, step51898⟩, True.intro⟩, True.intro⟩, step51899⟩, True.intro⟩
  decide +kernel

theorem step51900 : Forces 13 101 10 [1,2,0,0,5,6,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step51901 : Forces 13 101 10 [1,2,9,0,5,6,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51902 : Forces 13 101 10 [1,2,0,9,5,6,0,0,0,7,8,4] [] Required := by
  refine priced 10003 [(741,p 0xcb2a92730939441c834618830c2),(370,p 0x5d13c739839ca1c318818c2)] ?_
  decide +kernel

theorem step51903 : Forces 13 101 10 [1,2,0,0,5,6,9,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102887 : Forces 13 101 11 [1,2,0,0,5,6,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step102888 : Forces 13 101 11 [1,2,10,0,5,6,0,9,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102889 : Forces 13 101 11 [1,2,0,10,5,6,0,9,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102890 : Forces 13 101 11 [1,2,0,0,5,6,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step102891 : Forces 13 101 11 [1,2,0,0,5,6,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51904 : Forces 13 101 10 [1,2,0,0,5,6,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step102887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102888⟩, step102889⟩, True.intro⟩, True.intro⟩, step102890⟩, True.intro⟩, step102891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51905 : Forces 13 101 10 [1,2,0,0,5,6,0,0,9,7,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23228 : Forces 13 101 9 [1,2,0,0,5,6,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step51900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51901⟩, step51902⟩, True.intro⟩, True.intro⟩, step51903⟩, step51904⟩, step51905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10731 : Forces 13 101 8 [1,2,0,0,5,6,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23223⟩, step23224⟩, True.intro⟩, True.intro⟩, step23225⟩, step23226⟩, step23227⟩, True.intro⟩, step23228⟩, True.intro⟩
  decide +kernel

theorem step10732 : Forces 13 101 8 [1,2,0,0,5,6,0,0,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step4305 : Forces 13 101 7 [1,2,0,0,5,6,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step10725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10726⟩, step10727⟩, True.intro⟩, True.intro⟩, step10728⟩, step10729⟩, step10730⟩, step10731⟩, step10732⟩, True.intro⟩
  decide +kernel

theorem step10733 : Forces 13 101 8 [1,2,0,0,5,0,6,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10734 : Forces 13 101 8 [1,2,7,0,5,0,6,0,0,0,0,4] [] Required := by
  refine priced 10000 [(278,p 0xcb2caa520e4c831468a41852082902),(833,p 0xcb2caa4a0e44831468a41852082902),(139,p 0x6554d121071e318a),(694,p 0x1955344841c318c),(834,p 0x195494a4318c)] ?_
  decide +kernel

theorem step10735 : Forces 13 101 8 [1,2,0,7,5,0,6,0,0,0,0,4] [] Required := by
  refine priced 10002 [(556,p 0xcb2cae520e4c831441882c518828c2),(555,p 0xcb2caa4a0e44731439882c518828c2),(556,p 0x6554c8420318c),(555,p 0x2e5294)] ?_
  decide +kernel

theorem step23229 : Forces 13 101 9 [1,2,0,0,5,7,6,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step23230 : Forces 13 101 9 [1,2,8,0,5,7,6,0,0,0,0,4] [] Required := by
  refine priced 9997 [(263,p 0x6596592d0714830a41488e41872083902),(263,p 0x659659290714830941478e41872083902),(1053,p 0x195d544841c2108),(263,p 0x6555484202108)] ?_
  decide +kernel

theorem step23231 : Forces 13 101 9 [1,2,0,8,5,7,6,0,0,0,0,4] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step23232 : Forces 13 101 9 [1,2,0,0,5,7,6,8,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23233 : Forces 13 101 9 [1,2,0,0,5,7,6,0,8,0,0,4] [] Required := by
  refine priced 10000 [(476,p 0x6593149325a0e29061282913c718838c2),(953,p 0x1964a524990838b1c318818c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step23234 : Forces 13 101 9 [1,2,0,0,5,7,6,0,0,8,0,4] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cb25a0e29061282913c718838c2),(238,p 0x3262d45d3210710830d1c318818c2),(357,p 0x19316a2e990838d1c318818c2),(238,p 0x19316a2a990838d1c318818c2),(477,p 0x19316a2a990838b1c318818c2),(238,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step23235 : Forces 13 101 9 [1,2,0,0,5,7,6,0,0,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10736 : Forces 13 101 8 [1,2,0,0,5,7,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23230⟩, step23231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23232⟩, step23233⟩, step23234⟩, step23235⟩, True.intro⟩
  decide +kernel

theorem step23236 : Forces 13 101 9 [1,2,0,0,5,0,6,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step23237 : Forces 13 101 9 [1,2,8,0,5,0,6,7,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x6595ca4a04a4e44831468a41852082902),(1,p 0x195494a4318c),(1,p 0x175494a4318c),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step23238 : Forces 13 101 9 [1,2,0,8,5,0,6,7,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step23239 : Forces 13 101 9 [1,2,0,0,5,8,6,7,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23240 : Forces 13 101 9 [1,2,0,0,5,0,6,7,8,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step51906 : Forces 13 101 10 [1,2,0,0,5,0,6,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51907 : Forces 13 101 10 [1,2,9,0,5,0,6,7,0,8,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x18b5894a4318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step51908 : Forces 13 101 10 [1,2,0,9,5,0,6,7,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step51909 : Forces 13 101 10 [1,2,0,0,5,9,6,7,0,8,0,4] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step51910 : Forces 13 101 10 [1,2,0,0,5,0,6,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step51911 : Forces 13 101 10 [1,2,0,0,5,0,6,7,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23241 : Forces 13 101 9 [1,2,0,0,5,0,6,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step51906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51907⟩, step51908⟩, True.intro⟩, step51909⟩, True.intro⟩, True.intro⟩, step51910⟩, True.intro⟩, step51911⟩, True.intro⟩
  decide +kernel

theorem step51912 : Forces 13 101 10 [1,2,0,0,5,0,6,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51913 : Forces 13 101 10 [1,2,9,0,5,0,6,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51914 : Forces 13 101 10 [1,2,0,9,5,0,6,7,0,0,8,4] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step51915 : Forces 13 101 10 [1,2,0,0,5,9,6,7,0,0,8,4] [] Required := by
  refine priced 10007 [(385,p 0x1964c4a0624e2d2614929344718838c2),(128,p 0x657292812938d1c318818c2),(1154,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51916 : Forces 13 101 10 [1,2,0,0,5,0,6,7,9,0,8,4] [] Required := by
  refine priced 9996 [(290,p 0x19314918a40b51c992628f2c518828c2),(435,p 0x19314916a40a51c992628f2c518828c2),(289,p 0x19314916a40a51c992628d2c518828c2),(145,p 0x294a0c63091c318818c2),(145,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step102892 : Forces 13 101 11 [1,2,0,0,5,0,6,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step102893 : Forces 13 101 11 [1,2,10,0,5,0,6,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102894 : Forces 13 101 11 [1,2,0,10,5,0,6,7,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step102895 : Forces 13 101 11 [1,2,0,0,5,10,6,7,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step102896 : Forces 13 101 11 [1,2,0,0,5,0,6,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51917 : Forces 13 101 10 [1,2,0,0,5,0,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step102892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102893⟩, step102894⟩, True.intro⟩, step102895⟩, True.intro⟩, True.intro⟩, step102896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23242 : Forces 13 101 9 [1,2,0,0,5,0,6,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step51912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51913⟩, step51914⟩, True.intro⟩, step51915⟩, True.intro⟩, True.intro⟩, step51916⟩, step51917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10737 : Forces 13 101 8 [1,2,0,0,5,0,6,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23237⟩, step23238⟩, True.intro⟩, step23239⟩, True.intro⟩, True.intro⟩, step23240⟩, step23241⟩, step23242⟩, True.intro⟩
  decide +kernel

end Pure13L101
