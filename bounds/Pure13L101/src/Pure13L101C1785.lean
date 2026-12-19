import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19800 : Forces 13 101 8 [2,1,0,0,6,5,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step19801 : Forces 13 101 8 [2,1,7,0,6,5,0,0,0,0,0,4] [] Required := by
  refine priced 10004 [(487,p 0xcb2caea92730939478c41862083102),(225,p 0xcb2cae990730839468c41862082902),(599,p 0x6595534473982908),(75,p 0x32baa89e39cc),(224,p 0x32ba689e39cc),(375,p 0xcae9a239ce),(300,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step19802 : Forces 13 101 8 [2,1,0,7,6,5,0,0,0,0,0,4] [] Required := by
  refine priced 42 [(2,p 0xcb2cb2a92730839441c834618830c2),(2,p 0xcb2cae992730839439c82c518828c2),(1,p 0x65525291e39cc)] ?_
  decide +kernel

theorem step19803 : Forces 13 101 8 [2,1,0,0,6,5,7,0,0,0,0,4] [] Required := by
  refine priced 9999 [(476,p 0xcb2cb25a0e29061282913c718838c2),(714,p 0x32cae990838b1c318818c2),(239,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step44563 : Forces 13 101 9 [2,1,0,0,6,5,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step44564 : Forces 13 101 9 [2,1,8,0,6,5,0,7,0,0,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step44565 : Forces 13 101 9 [2,1,0,8,6,5,0,7,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44566 : Forces 13 101 9 [2,1,0,0,6,5,8,7,0,0,0,4] [] Required := by
  refine priced 10006 [(90,p 0x65964c4a0624e312616929334618830c2),(451,p 0x65964c4a0524e292612929134618830c2),(1171,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44567 : Forces 13 101 9 [2,1,0,0,6,5,0,7,8,0,0,4] [] Required := by
  refine priced 10000 [(89,p 0x659314918a41930e616729334618830c2),(711,p 0x659314918a41528e612728d34618830c2),(133,p 0x32c94a48a52088e73091c318818c2)] ?_
  decide +kernel

theorem step44568 : Forces 13 101 9 [2,1,0,0,6,5,0,7,0,8,0,4] [] Required := by
  refine priced 9999 [(294,p 0x64c5a8c98941528e612729134618830c2),(98,p 0x64c5a8c98941528e612728f34618830c2),(294,p 0x64c5a8c98941524e612728f34618830c2),(392,p 0x64c5a8a9294111ce60e728b1c318818c2),(197,p 0x18b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step91859 : Forces 13 101 10 [2,1,0,0,6,5,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91860 : Forces 13 101 10 [2,1,9,0,6,5,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91861 : Forces 13 101 10 [2,1,0,9,6,5,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91862 : Forces 13 101 10 [2,1,0,0,6,5,9,7,0,0,8,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step91863 : Forces 13 101 10 [2,1,0,0,6,5,0,7,9,0,8,4] [] Required := by
  refine priced 9999 [(256,p 0x19314918a41728e612729134618830c2),(513,p 0x19314918a41528e612728d34618830c2),(257,p 0x64a52488e73091c318818c2)] ?_
  decide +kernel

theorem step155222 : Forces 13 101 11 [2,1,0,0,6,5,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155223 : Forces 13 101 11 [2,1,10,0,6,5,0,7,0,9,8,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step155224 : Forces 13 101 11 [2,1,0,10,6,5,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step155225 : Forces 13 101 11 [2,1,0,0,6,5,10,7,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155226 : Forces 13 101 11 [2,1,0,0,6,5,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91864 : Forces 13 101 10 [2,1,0,0,6,5,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step155222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155223⟩, step155224⟩, True.intro⟩, True.intro⟩, step155225⟩, True.intro⟩, step155226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44569 : Forces 13 101 9 [2,1,0,0,6,5,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step91859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91860⟩, step91861⟩, True.intro⟩, True.intro⟩, step91862⟩, True.intro⟩, step91863⟩, step91864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19804 : Forces 13 101 8 [2,1,0,0,6,5,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44564⟩, step44565⟩, True.intro⟩, True.intro⟩, step44566⟩, True.intro⟩, step44567⟩, step44568⟩, step44569⟩, True.intro⟩
  decide +kernel

theorem step19805 : Forces 13 101 8 [2,1,0,0,6,5,0,0,7,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0xcb2629265524e612728f34618830c2),(666,p 0xcb25a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step44570 : Forces 13 101 9 [2,1,0,0,6,5,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44571 : Forces 13 101 9 [2,1,8,0,6,5,0,0,0,7,0,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step44572 : Forces 13 101 9 [2,1,0,8,6,5,0,0,0,7,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step44573 : Forces 13 101 9 [2,1,0,0,6,5,8,0,0,7,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step91865 : Forces 13 101 10 [2,1,0,0,6,5,0,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91866 : Forces 13 101 10 [2,1,9,0,6,5,0,8,0,7,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step91867 : Forces 13 101 10 [2,1,0,9,6,5,0,8,0,7,0,4] [] Required := by
  refine priced 10003 [(256,p 0x3262d464c4a0992730839441c834618830c2),(513,p 0x3262d464c4a0992730839439c82c518828c2),(257,p 0x3262d464b4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step91868 : Forces 13 101 10 [2,1,0,0,6,5,9,8,0,7,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91869 : Forces 13 101 10 [2,1,0,0,6,5,0,8,9,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step155227 : Forces 13 101 11 [2,1,0,0,6,5,0,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155228 : Forces 13 101 11 [2,1,10,0,6,5,0,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155229 : Forces 13 101 11 [2,1,0,10,6,5,0,8,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step155230 : Forces 13 101 11 [2,1,0,0,6,5,10,8,0,7,9,4] [] Required := by
  refine priced 10006 [(139,p 0x64c4a0624e292612929134618830c2),(417,p 0x326250292712931134618830c2),(1111,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step155231 : Forces 13 101 11 [2,1,0,0,6,5,0,8,10,7,9,4] [] Required := by
  refine priced 10003 [(667,p 0x1528e612728f34618830c2),(666,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step91870 : Forces 13 101 10 [2,1,0,0,6,5,0,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step155227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155228⟩, step155229⟩, True.intro⟩, True.intro⟩, step155230⟩, True.intro⟩, step155231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44574 : Forces 13 101 9 [2,1,0,0,6,5,0,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step91865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91866⟩, step91867⟩, True.intro⟩, True.intro⟩, step91868⟩, True.intro⟩, step91869⟩, True.intro⟩, step91870⟩, True.intro⟩
  decide +kernel

theorem step44575 : Forces 13 101 9 [2,1,0,0,6,5,0,0,8,7,0,4] [] Required := by
  refine priced 10005 [(556,p 0x64c5a862d265524e612728f34618830c2),(555,p 0x64c5a862d24d11ce60e728d1c318818c2),(556,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91871 : Forces 13 101 10 [2,1,0,0,6,5,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step91872 : Forces 13 101 10 [2,1,9,0,6,5,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91873 : Forces 13 101 10 [2,1,0,9,6,5,0,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step91874 : Forces 13 101 10 [2,1,0,0,6,5,9,0,0,7,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step155232 : Forces 13 101 11 [2,1,0,0,6,5,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155233 : Forces 13 101 11 [2,1,10,0,6,5,0,9,0,7,8,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step155234 : Forces 13 101 11 [2,1,0,10,6,5,0,9,0,7,8,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155235 : Forces 13 101 11 [2,1,0,0,6,5,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step155236 : Forces 13 101 11 [2,1,0,0,6,5,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step91875 : Forces 13 101 10 [2,1,0,0,6,5,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step155232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155233⟩, step155234⟩, True.intro⟩, True.intro⟩, step155235⟩, True.intro⟩, step155236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91876 : Forces 13 101 10 [2,1,0,0,6,5,0,0,9,7,8,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step44576 : Forces 13 101 9 [2,1,0,0,6,5,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step91871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91872⟩, step91873⟩, True.intro⟩, True.intro⟩, step91874⟩, step91875⟩, step91876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19806 : Forces 13 101 8 [2,1,0,0,6,5,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44571⟩, step44572⟩, True.intro⟩, True.intro⟩, step44573⟩, step44574⟩, step44575⟩, True.intro⟩, step44576⟩, True.intro⟩
  decide +kernel

theorem step19807 : Forces 13 101 8 [2,1,0,0,6,5,0,0,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step8996 : Forces 13 101 7 [2,1,0,0,6,5,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19801⟩, step19802⟩, True.intro⟩, True.intro⟩, step19803⟩, step19804⟩, step19805⟩, step19806⟩, step19807⟩, True.intro⟩
  decide +kernel

theorem step19808 : Forces 13 101 8 [2,1,0,0,0,5,6,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step19809 : Forces 13 101 8 [2,1,7,0,0,5,6,0,0,0,0,4] [] Required := by
  refine priced 10003 [(67,p 0xcb2cb2520e29062678e41872083902),(600,p 0xcb2ca64a0e21061e68841842082102),(1066,p 0xcb2aa64a0e21061e58841842082102),(800,p 0x6554c8420314a)] ?_
  decide +kernel

theorem step19810 : Forces 13 101 8 [2,1,0,7,0,5,6,0,0,0,0,4] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step19811 : Forces 13 101 8 [2,1,0,0,7,5,6,0,0,0,0,4] [] Required := by
  refine priced 9999 [(476,p 0xcb2cb25a0e29061282913c718838c2),(714,p 0x32cae990838b1c318818c2),(239,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step19812 : Forces 13 101 8 [2,1,0,0,0,5,6,7,0,0,0,4] [] Required := by
  refine priced 10003 [(178,p 0xcb2c98940c49c5a4c4d13c718838c2),(889,p 0xcb2b94940949c4a4c44d24418820c2),(133,p 0x6595494a04a4e3cd24418820c2),(400,p 0xcb24a523491c318818c2),(444,p 0x5ca5282108)] ?_
  decide +kernel

theorem step44577 : Forces 13 101 9 [2,1,0,0,0,5,6,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step44578 : Forces 13 101 9 [2,1,8,0,0,5,6,0,7,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step44579 : Forces 13 101 9 [2,1,0,8,0,5,6,0,7,0,0,4] [] Required := by
  refine priced 9996 [(222,p 0x659314932620e2d062649483c718838c2),(222,p 0x65931492a4a0e25061e394824418820c2),(667,p 0x6593149264a0e21061e314824418820c2),(222,p 0x6592d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step44580 : Forces 13 101 9 [2,1,0,0,8,5,6,0,7,0,0,4] [] Required := by
  refine priced 10002 [(222,p 0x659314932620e29061482913c718838c2),(445,p 0x65931492a4a0e250610828f2c518828c2),(222,p 0x1964b524990838b1c318818c2),(667,p 0x1964a524990838b1c318818c2)] ?_
  decide +kernel

theorem step44581 : Forces 13 101 9 [2,1,0,0,0,5,6,8,7,0,0,4] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step44582 : Forces 13 101 9 [2,1,0,0,0,5,6,0,7,8,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step91877 : Forces 13 101 10 [2,1,0,0,0,5,6,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step91878 : Forces 13 101 10 [2,1,9,0,0,5,6,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91879 : Forces 13 101 10 [2,1,0,9,0,5,6,0,7,0,8,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155237 : Forces 13 101 11 [2,1,0,0,9,5,6,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155238 : Forces 13 101 11 [2,1,10,0,9,5,6,0,7,0,8,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step155239 : Forces 13 101 11 [2,1,0,10,9,5,6,0,7,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step155240 : Forces 13 101 11 [2,1,0,0,9,5,6,10,7,0,8,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step155241 : Forces 13 101 11 [2,1,0,0,9,5,6,0,7,10,8,4] [] Required := by
  refine priced 10000 [(667,p 0x15250712830f24418820c2),(666,p 0x13250710830d24418820c2),(667,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step91880 : Forces 13 101 10 [2,1,0,0,9,5,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step155237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155238⟩, step155239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155240⟩, True.intro⟩, step155241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91881 : Forces 13 101 10 [2,1,0,0,0,5,6,9,7,0,8,4] [] Required := by
  refine priced 10000 [(155,p 0x19314918a40c51c628c5d334618830c2),(310,p 0x64c524529044f24418820c2),(543,p 0x3262923cd24418820c2),(310,p 0x325a923cd24418820c2),(387,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step91882 : Forces 13 101 10 [2,1,0,0,0,5,6,0,7,9,8,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44583 : Forces 13 101 9 [2,1,0,0,0,5,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step91877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91878⟩, step91879⟩, step91880⟩, True.intro⟩, True.intro⟩, step91881⟩, True.intro⟩, step91882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19813 : Forces 13 101 8 [2,1,0,0,0,5,6,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step44577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44578⟩, step44579⟩, step44580⟩, True.intro⟩, True.intro⟩, step44581⟩, True.intro⟩, step44582⟩, step44583⟩, True.intro⟩
  decide +kernel

theorem step44584 : Forces 13 101 9 [2,1,0,0,0,5,6,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44585 : Forces 13 101 9 [2,1,8,0,0,5,6,0,0,7,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step44586 : Forces 13 101 9 [2,1,0,8,0,5,6,0,0,7,0,4] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8caa4a0e250622394824418820c2),(555,p 0x64c5a8caa4a0e21061e394824418820c2),(556,p 0x64c5a8aa6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step44587 : Forces 13 101 9 [2,1,0,0,8,5,6,0,0,7,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step44588 : Forces 13 101 9 [2,1,0,0,0,5,6,8,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step44589 : Forces 13 101 9 [2,1,0,0,0,5,6,0,8,7,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step91883 : Forces 13 101 10 [2,1,0,0,0,5,6,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step91884 : Forces 13 101 10 [2,1,9,0,0,5,6,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155242 : Forces 13 101 11 [2,1,0,9,0,5,6,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155243 : Forces 13 101 11 [2,1,10,9,0,5,6,0,0,7,8,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step155244 : Forces 13 101 11 [2,1,0,9,10,5,6,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395750 : Forces 13 101 14 [2,1,0,9,0,5,6,10,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395751 : Forces 13 101 14 [2,1,13,9,0,5,6,10,0,7,8,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step395752 : Forces 13 101 14 [2,1,0,9,13,5,6,10,0,7,8,4] [] Required := by
  refine priced 10001 [(1176,p 0x64a4a04a4e24418820c2),(589,p 0x2a4a5024418818c2)] ?_
  decide +kernel

theorem step395753 : Forces 13 101 14 [2,1,0,9,0,5,6,10,13,7,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step332585 : Forces 13 101 13 [2,1,0,9,0,5,6,10,0,7,8,4] [] Required := by
  refine splitGap ?_ step395750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395751⟩, True.intro⟩, step395752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237099 : Forces 13 101 12 [2,1,0,9,0,5,6,10,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step332585
  decide +kernel

theorem step155245 : Forces 13 101 11 [2,1,0,9,0,5,6,10,0,7,8,4] [] Required := by
  refine advance 5 7 ?_ step237099
  decide +kernel

theorem step155246 : Forces 13 101 11 [2,1,0,9,0,5,6,0,10,7,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91885 : Forces 13 101 10 [2,1,0,9,0,5,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step155242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155243⟩, True.intro⟩, step155244⟩, True.intro⟩, True.intro⟩, step155245⟩, step155246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91886 : Forces 13 101 10 [2,1,0,0,9,5,6,0,0,7,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step91887 : Forces 13 101 10 [2,1,0,0,0,5,6,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91888 : Forces 13 101 10 [2,1,0,0,0,5,6,0,9,7,8,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44590 : Forces 13 101 9 [2,1,0,0,0,5,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step91883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91884⟩, step91885⟩, step91886⟩, True.intro⟩, True.intro⟩, step91887⟩, step91888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19814 : Forces 13 101 8 [2,1,0,0,0,5,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44585⟩, step44586⟩, step44587⟩, True.intro⟩, True.intro⟩, step44588⟩, step44589⟩, True.intro⟩, step44590⟩, True.intro⟩
  decide +kernel

theorem step19815 : Forces 13 101 8 [2,1,0,0,0,5,6,0,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step8997 : Forces 13 101 7 [2,1,0,0,0,5,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19809⟩, step19810⟩, step19811⟩, True.intro⟩, True.intro⟩, step19812⟩, step19813⟩, step19814⟩, step19815⟩, True.intro⟩
  decide +kernel

end Pure13L101
