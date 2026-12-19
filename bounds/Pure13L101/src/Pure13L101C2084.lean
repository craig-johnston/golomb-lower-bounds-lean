import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9323 : Forces 13 101 7 [0,1,0,0,0,0,0,4,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c4a09a689e58a310b),(1,p 0x196494a09a279a4883109),(1,p 0x194c94a089e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step47916 : Forces 13 101 9 [6,1,0,0,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step47917 : Forces 13 101 9 [6,1,8,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6593128269a268a41852082902),(2,p 0x3299294113cd24420c2104),(1,p 0x5532528226962108),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step98116 : Forces 13 101 10 [6,1,0,8,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98117 : Forces 13 101 10 [6,1,9,8,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step98118 : Forces 13 101 10 [6,1,0,8,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step164150 : Forces 13 101 11 [6,1,0,8,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164151 : Forces 13 101 11 [6,1,10,8,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164152 : Forces 13 101 11 [6,1,0,8,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step251106 : Forces 13 101 12 [6,1,0,8,0,9,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251107 : Forces 13 101 12 [6,1,11,8,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step251108 : Forces 13 101 12 [6,1,0,8,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step251109 : Forces 13 101 12 [6,1,0,8,0,9,10,4,11,0,3,2] [] Required := by
  refine priced 10005 [(109,p 0x64c5246290294722414834618828c2),(761,p 0x64c524629029472239482c518828c2),(326,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step251110 : Forces 13 101 12 [6,1,0,8,0,9,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164153 : Forces 13 101 11 [6,1,0,8,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step251106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251107⟩, True.intro⟩, step251108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251109⟩, step251110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164154 : Forces 13 101 11 [6,1,0,8,0,9,0,4,10,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a41524e622414834618828c2),(2,p 0x19314918a41324e62231482c518820c2),(1,p 0x19294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step251111 : Forces 13 101 12 [6,1,0,8,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251112 : Forces 13 101 12 [6,1,11,8,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step347823 : Forces 13 101 13 [6,1,0,8,11,9,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347824 : Forces 13 101 13 [6,1,12,8,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431753 : Forces 13 101 15 [6,1,0,8,11,9,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431754 : Forces 13 101 15 [6,1,14,8,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431755 : Forces 13 101 15 [6,1,0,8,11,9,12,4,14,10,3,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step403214 : Forces 13 101 14 [6,1,0,8,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step431753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347825 : Forces 13 101 13 [6,1,0,8,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step403214
  decide +kernel

theorem step347826 : Forces 13 101 13 [6,1,0,8,11,9,0,4,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step251113 : Forces 13 101 12 [6,1,0,8,11,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step347823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347825⟩, True.intro⟩, step347826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251114 : Forces 13 101 12 [6,1,0,8,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step251115 : Forces 13 101 12 [6,1,0,8,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step164155 : Forces 13 101 11 [6,1,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step251111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251112⟩, True.intro⟩, step251113⟩, True.intro⟩, step251114⟩, True.intro⟩, step251115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98119 : Forces 13 101 10 [6,1,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164151⟩, True.intro⟩, step164152⟩, True.intro⟩, step164153⟩, True.intro⟩, step164154⟩, step164155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164156 : Forces 13 101 11 [6,1,0,8,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164157 : Forces 13 101 11 [6,1,10,8,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step164158 : Forces 13 101 11 [6,1,0,8,10,0,9,4,0,0,3,2] [] Required := by
  refine priced 10001 [(536,p 0x1964c4a05a4e4c8314418834618828c2),(357,p 0x1964c4a04a4e44831439882c518828c2),(178,p 0x653252822318a24418818c2)] ?_
  decide +kernel

theorem step251116 : Forces 13 101 12 [6,1,0,8,0,10,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251117 : Forces 13 101 12 [6,1,11,8,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step251118 : Forces 13 101 12 [6,1,0,8,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step251119 : Forces 13 101 12 [6,1,0,8,0,10,9,4,11,0,3,2] [] Required := by
  refine priced 10005 [(109,p 0x64c5246290294722414834618828c2),(761,p 0x64c524629029472239482c518828c2),(326,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step347827 : Forces 13 101 13 [6,1,0,8,0,10,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347828 : Forces 13 101 13 [6,1,12,8,0,10,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step347829 : Forces 13 101 13 [6,1,0,8,12,10,9,4,0,11,3,2] [] Required := by
  refine priced 10004 [(698,p 0xc98940c49c4a4c34618828c2),(465,p 0x264a5024418818c2)] ?_
  decide +kernel

theorem step347830 : Forces 13 101 13 [6,1,0,8,0,10,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step251120 : Forces 13 101 12 [6,1,0,8,0,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step347827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347828⟩, True.intro⟩, step347829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164159 : Forces 13 101 11 [6,1,0,8,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step251116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251117⟩, True.intro⟩, step251118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251119⟩, step251120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164160 : Forces 13 101 11 [6,1,0,8,0,0,9,4,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40a51c9a239482c518828c2),(417,p 0x64a52489e294824418820c2)] ?_
  decide +kernel

theorem step164161 : Forces 13 101 11 [6,1,0,8,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step98120 : Forces 13 101 10 [6,1,0,8,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164157⟩, True.intro⟩, step164158⟩, step164159⟩, True.intro⟩, True.intro⟩, step164160⟩, step164161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98121 : Forces 13 101 10 [6,1,0,8,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 51 [(2,p 0x32629231482a9a239482c518828c2),(1,p 0x3262923148269a239482c518828c2),(2,p 0x3262923148269a231482c518828c2),(1,p 0x1929492689a294824418820c2)] ?_
  decide +kernel

theorem step98122 : Forces 13 101 10 [6,1,0,8,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 10004 [(323,p 0x193128329a2414834618828c2),(645,p 0x193128268a231482c518820c2),(645,p 0x44d14a50e18c4)] ?_
  decide +kernel

theorem step47918 : Forces 13 101 9 [6,1,0,8,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step98116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98117⟩, True.intro⟩, step98118⟩, step98119⟩, step98120⟩, True.intro⟩, step98121⟩, step98122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98123 : Forces 13 101 10 [6,1,0,0,8,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step98124 : Forces 13 101 10 [6,1,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x32c98941344831468a41852082902),(2,p 0x194c94a089e318a2c420c2104),(2,p 0x3299294113463142908),(4,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step98125 : Forces 13 101 10 [6,1,0,9,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step164162 : Forces 13 101 11 [6,1,0,0,8,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step164163 : Forces 13 101 11 [6,1,10,0,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step164164 : Forces 13 101 11 [6,1,0,10,8,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step164165 : Forces 13 101 11 [6,1,0,0,8,9,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164166 : Forces 13 101 11 [6,1,0,0,8,9,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x19314918a41524e612728f34618828c2),(702,p 0x19314918a41324e610728d2c518820c2),(175,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step164167 : Forces 13 101 11 [6,1,0,0,8,9,0,4,0,10,3,2] [] Required := by
  refine priced 10000 [(769,p 0xc98941320e610728d2c518820c2),(769,p 0x4c94a088e730b1c318818c2),(770,p 0x264a5044739858e18c4)] ?_
  decide +kernel

theorem step98126 : Forces 13 101 10 [6,1,0,0,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164163⟩, step164164⟩, True.intro⟩, True.intro⟩, step164165⟩, True.intro⟩, step164166⟩, step164167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164168 : Forces 13 101 11 [6,1,0,0,8,0,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164169 : Forces 13 101 11 [6,1,10,0,8,0,9,4,0,0,3,2] [] Required := by
  refine priced 10002 [(741,p 0x1964c4a04a4e4c831468a41852082902),(370,p 0x653252822318a2c420c2104),(741,p 0xca64a503c63142908),(370,p 0x1294863182108)] ?_
  decide +kernel

theorem step164170 : Forces 13 101 11 [6,1,0,10,8,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a05a4e4c8314418834618828c2),(435,p 0x1964c4a04a4e44831439882c518828c2),(434,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step164171 : Forces 13 101 11 [6,1,0,0,8,10,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164172 : Forces 13 101 11 [6,1,0,0,8,0,9,4,10,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x19314918a40c51c992629134618828c2),(625,p 0x19314918a40c51c992628f2c518828c2),(1042,p 0x631848e18c4)] ?_
  decide +kernel

theorem step164173 : Forces 13 101 11 [6,1,0,0,8,0,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step98127 : Forces 13 101 10 [6,1,0,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164169⟩, step164170⟩, True.intro⟩, step164171⟩, True.intro⟩, True.intro⟩, step164172⟩, step164173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98128 : Forces 13 101 10 [6,1,0,0,8,0,0,4,9,0,3,2] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step98129 : Forces 13 101 10 [6,1,0,0,8,0,0,4,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x19312826890628d2c518820c2),(1,p 0x1294913c631458e18c4)] ?_
  decide +kernel

theorem step47919 : Forces 13 101 9 [6,1,0,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step98123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98124⟩, step98125⟩, True.intro⟩, step98126⟩, step98127⟩, True.intro⟩, step98128⟩, step98129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98130 : Forces 13 101 10 [6,1,0,0,0,8,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step98131 : Forces 13 101 10 [6,1,9,0,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e62268a41852082102),(834,p 0x194c94a0890730d2c420c2104),(833,p 0x294a)] ?_
  decide +kernel

theorem step164174 : Forces 13 101 11 [6,1,0,9,0,8,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164175 : Forces 13 101 11 [6,1,10,9,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164176 : Forces 13 101 11 [6,1,0,9,10,8,0,4,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step251121 : Forces 13 101 12 [6,1,0,9,0,8,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251122 : Forces 13 101 12 [6,1,11,9,0,8,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step251123 : Forces 13 101 12 [6,1,0,9,11,8,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x32c98940c49c4a4c34618828c2),(357,p 0x32c98940a49c4a4c34618828c2),(715,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step251124 : Forces 13 101 12 [6,1,0,9,0,8,10,4,11,0,3,2] [] Required := by
  refine priced 10005 [(109,p 0x64c5246290294722414834618828c2),(761,p 0x64c524629029472239482c518828c2),(326,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step251125 : Forces 13 101 12 [6,1,0,9,0,8,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164177 : Forces 13 101 11 [6,1,0,9,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step251121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251122⟩, True.intro⟩, step251123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251124⟩, step251125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164178 : Forces 13 101 11 [6,1,0,9,0,8,0,4,10,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a41524e622414834618828c2),(2,p 0x19314918a41324e62231482c518820c2),(1,p 0x19294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step251126 : Forces 13 101 12 [6,1,0,9,0,8,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251127 : Forces 13 101 12 [6,1,11,9,0,8,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step347831 : Forces 13 101 13 [6,1,0,9,11,8,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347832 : Forces 13 101 13 [6,1,12,9,11,8,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347833 : Forces 13 101 13 [6,1,0,9,11,8,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step347834 : Forces 13 101 13 [6,1,0,9,11,8,0,4,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step251128 : Forces 13 101 12 [6,1,0,9,11,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step347831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347833⟩, True.intro⟩, step347834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251129 : Forces 13 101 12 [6,1,0,9,0,8,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step251130 : Forces 13 101 12 [6,1,0,9,0,8,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step164179 : Forces 13 101 11 [6,1,0,9,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step251126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251127⟩, True.intro⟩, step251128⟩, True.intro⟩, step251129⟩, True.intro⟩, step251130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98132 : Forces 13 101 10 [6,1,0,9,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164175⟩, True.intro⟩, step164176⟩, True.intro⟩, step164177⟩, True.intro⟩, step164178⟩, step164179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164180 : Forces 13 101 11 [6,1,0,0,9,8,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step164181 : Forces 13 101 11 [6,1,10,0,9,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step164182 : Forces 13 101 11 [6,1,0,10,9,8,0,4,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step164183 : Forces 13 101 11 [6,1,0,0,9,8,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164184 : Forces 13 101 11 [6,1,0,0,9,8,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x19314918a41524e612728f34618828c2),(702,p 0x19314918a41324e610728d2c518820c2),(175,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step164185 : Forces 13 101 11 [6,1,0,0,9,8,0,4,0,10,3,2] [] Required := by
  refine priced 10000 [(769,p 0xc98941320e610728d2c518820c2),(769,p 0x4c94a088e730b1c318818c2),(770,p 0x264a5044739858e18c4)] ?_
  decide +kernel

theorem step98133 : Forces 13 101 10 [6,1,0,0,9,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164181⟩, step164182⟩, True.intro⟩, True.intro⟩, step164183⟩, True.intro⟩, step164184⟩, step164185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164186 : Forces 13 101 11 [6,1,0,0,0,8,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step164187 : Forces 13 101 11 [6,1,10,0,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step251131 : Forces 13 101 12 [6,1,0,10,0,8,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251132 : Forces 13 101 12 [6,1,11,10,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step251133 : Forces 13 101 12 [6,1,0,10,11,8,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step251134 : Forces 13 101 12 [6,1,0,10,0,8,9,4,11,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520628e294626414834618828c2),(555,p 0x1929491a294824418818c2),(556,p 0x529414a50e18c4)] ?_
  decide +kernel

theorem step251135 : Forces 13 101 12 [6,1,0,10,0,8,9,4,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x64c4a0524e252622314824418820c2),(2381,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step164188 : Forces 13 101 11 [6,1,0,10,0,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step251131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251132⟩, True.intro⟩, step251133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251134⟩, step251135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164189 : Forces 13 101 11 [6,1,0,0,10,8,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164190 : Forces 13 101 11 [6,1,0,0,0,8,9,4,10,0,3,2] [] Required := by
  refine priced 50 [(2,p 0xc98a48c520528e4cf2c518828c2),(3,p 0xc98a48c520528e44d2c518820c2),(4,p 0x1648e18c4),(2,p 0x2108)] ?_
  decide +kernel

theorem step164191 : Forces 13 101 11 [6,1,0,0,0,8,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step98134 : Forces 13 101 10 [6,1,0,0,0,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164187⟩, step164188⟩, step164189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164190⟩, step164191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98135 : Forces 13 101 10 [6,1,0,0,0,8,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(286,p 0x32629231482a49cc4cf34618828c2),(571,p 0x32629231482649cc44d2c518820c2),(286,p 0x32629229482649cc3cd24418820c2),(286,p 0x1ce71648e18c4)] ?_
  decide +kernel

theorem step98136 : Forces 13 101 10 [6,1,0,0,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d2c518820c2),(1,p 0x4a5220e71648e18c4),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step47920 : Forces 13 101 9 [6,1,0,0,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step98130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98131⟩, step98132⟩, step98133⟩, True.intro⟩, step98134⟩, True.intro⟩, step98135⟩, step98136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98137 : Forces 13 101 10 [6,1,0,0,0,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step98138 : Forces 13 101 10 [6,1,9,0,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x32a92940949c89a58841842082102),(1428,p 0x174c94a07962108),(1429,p 0x5494a46962108),(2857,p 0x294a)] ?_
  decide +kernel

theorem step98139 : Forces 13 101 10 [6,1,0,9,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(227,p 0x32c98940c49c9a2414834618828c2),(228,p 0x32c98940c49c9a241482c518828c2),(227,p 0x32c98940b49c9a241482c518828c2),(682,p 0x194c94a089a294824418818c2)] ?_
  decide +kernel

theorem step164192 : Forces 13 101 11 [6,1,0,0,9,0,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164193 : Forces 13 101 11 [6,1,10,0,9,0,8,4,0,0,3,2] [] Required := by
  refine priced 10002 [(741,p 0x1964c4a04a4e4c831468a41852082902),(370,p 0x653252822318a2c420c2104),(741,p 0xca64a503c63142908),(370,p 0x1294863182108)] ?_
  decide +kernel

theorem step164194 : Forces 13 101 11 [6,1,0,10,9,0,8,4,0,0,3,2] [] Required := by
  refine priced 10004 [(619,p 0x1964c4a0624e4c8314418834618828c2),(103,p 0x1964c4a0524e44831439882c518828c2),(412,p 0x653252822318a24418818c2),(103,p 0x324a5218c60e18c4)] ?_
  decide +kernel

theorem step164195 : Forces 13 101 11 [6,1,0,0,9,10,8,4,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164196 : Forces 13 101 11 [6,1,0,0,9,0,8,4,10,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x19314918a40c51c992629134618828c2),(625,p 0x19314918a40c51c992628f2c518828c2),(1042,p 0x631848e18c4)] ?_
  decide +kernel

theorem step164197 : Forces 13 101 11 [6,1,0,0,9,0,8,4,0,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c99062912c518828c2),(3,p 0x12948731848e18c4)] ?_
  decide +kernel

theorem step98140 : Forces 13 101 10 [6,1,0,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step164192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164193⟩, step164194⟩, True.intro⟩, step164195⟩, True.intro⟩, True.intro⟩, step164196⟩, step164197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98141 : Forces 13 101 10 [6,1,0,0,0,9,8,4,0,0,3,2] [] Required := by
  refine priced 10004 [(194,p 0x32c98940c49c4a4c4d134618828c2),(389,p 0x32c98940a49c4a4c44f2c518820c2),(485,p 0x194c94a04a4e34b24418818c2),(777,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step98142 : Forces 13 101 10 [6,1,0,0,0,0,8,4,9,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x326292314818a3934cf2c518828c2),(769,p 0xa52879648e18c4),(770,p 0x69648e18c4)] ?_
  decide +kernel

theorem step98143 : Forces 13 101 10 [6,1,0,0,0,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step47921 : Forces 13 101 9 [6,1,0,0,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step98137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98138⟩, step98139⟩, step98140⟩, step98141⟩, True.intro⟩, True.intro⟩, step98142⟩, step98143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47922 : Forces 13 101 9 [6,1,0,0,0,0,0,4,8,0,3,2] [] Required := by
  refine priced 10002 [(886,p 0x64c52462904d344f2c518828c2),(73,p 0x64c52462904d344b24418820c2),(148,p 0x64c52462904d134b24418820c2),(37,p 0x529444f2c91c318818c2),(295,p 0x44d14a50e18c4)] ?_
  decide +kernel

theorem step47923 : Forces 13 101 9 [6,1,0,0,0,0,0,4,0,8,3,2] [] Required := by
  refine priced 11 [(1,p 0x3262504d13cd2c518820c2),(1,p 0x264a5044f34b1c318818c2),(1,p 0x226962108)] ?_
  decide +kernel

theorem step20909 : Forces 13 101 8 [6,1,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step47916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47917⟩, step47918⟩, step47919⟩, step47920⟩, step47921⟩, True.intro⟩, step47922⟩, step47923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9324 : Forces 13 101 7 [6,1,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20909
  decide +kernel

theorem step9325 : Forces 13 101 7 [0,1,6,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0xcb262504d344d18830a410b),(555,p 0xcb24a504d13cb1483084109),(556,p 0x65325282279e4884187),(3333,p 0x3)] ?_
  decide +kernel

theorem step9326 : Forces 13 101 7 [0,1,0,6,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(157,p 0xcb2625065744829068c310b),(22,p 0xcb2625065344829068c310b),(246,p 0xcb262505d344829068c310b),(22,p 0xcb262505d344829058a3109),(336,p 0xcb262504d144629058a3109),(224,p 0xcaa4a504513462904883109),(223,p 0xca64a504513452904883107)] ?_
  decide +kernel

theorem step9327 : Forces 13 101 7 [0,1,0,0,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504d320c51e58a310b),(834,p 0xca64a5044f18c5163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step9328 : Forces 13 101 7 [0,1,0,0,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(132,p 0xcb2625064a3988a268c310b),(131,p 0xcb262504c939889e58a310b),(526,p 0xcb262504c939889a58a3109),(395,p 0xca64a5044839869a4883107),(395,p 0xca64a504473986963863107)] ?_
  decide +kernel

theorem step9329 : Forces 13 101 7 [0,1,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0xcb262503127269a268c310b),(257,p 0xcb2625031272689e58a310b),(513,p 0xca64a502527226964883107),(769,p 0x65325281e6963863107)] ?_
  decide +kernel

theorem step9330 : Forces 13 101 7 [0,1,0,0,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a48c520aa699e68c310b),(217,p 0xc98a48a5209a679a58a3109),(218,p 0xc98a48a5209a679a4883109),(434,p 0x64c52499e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step9331 : Forces 13 101 7 [0,1,0,0,0,0,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(588,p 0x64c4a0aa289e58a3109),(588,p 0x5ca4a08a279a4883109),(589,p 0xa4a489e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step3552 : Forces 13 101 6 [0,1,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step9323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step9324⟩, True.intro⟩, step9325⟩, step9326⟩, step9327⟩, step9328⟩, step9329⟩, True.intro⟩, step9330⟩, step9331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1139 : Forces 13 101 5 [0,1,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3552
  decide +kernel

end Pure13L101
