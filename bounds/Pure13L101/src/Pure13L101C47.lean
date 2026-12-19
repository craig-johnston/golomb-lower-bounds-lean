import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22641 : Forces 13 101 9 [1,2,0,0,0,5,0,7,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22642 : Forces 13 101 9 [1,2,8,0,0,5,0,7,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step50903 : Forces 13 101 10 [1,2,0,8,0,5,0,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50904 : Forces 13 101 10 [1,2,9,8,0,5,0,7,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step50905 : Forces 13 101 10 [1,2,0,8,9,5,0,7,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step166241 : Forces 13 101 12 [1,2,0,8,0,5,9,7,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166242 : Forces 13 101 12 [1,2,11,8,0,5,9,7,0,0,4,6] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step166243 : Forces 13 101 12 [1,2,0,8,11,5,9,7,0,0,4,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step166244 : Forces 13 101 12 [1,2,0,8,0,5,9,7,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166245 : Forces 13 101 12 [1,2,0,8,0,5,9,7,0,11,4,6] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step101337 : Forces 13 101 11 [1,2,0,8,0,5,9,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step166241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166242⟩, True.intro⟩, step166243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166244⟩, step166245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50906 : Forces 13 101 10 [1,2,0,8,0,5,9,7,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101337
  decide +kernel

theorem step166246 : Forces 13 101 12 [1,2,0,8,0,5,0,7,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166247 : Forces 13 101 12 [1,2,11,8,0,5,0,7,9,0,4,6] [] Required := by
  refine priced 10002 [(392,p 0xc98a48c52099273111ca40c51862883142),(588,p 0x19314914a41324e61e3148),(393,p 0xc98a49320e61e3148)] ?_
  decide +kernel

theorem step166248 : Forces 13 101 12 [1,2,0,8,11,5,0,7,9,0,4,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step166249 : Forces 13 101 12 [1,2,0,8,0,5,11,7,9,0,4,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step166250 : Forces 13 101 12 [1,2,0,8,0,5,0,7,9,11,4,6] [] Required := by
  refine priced 5000 [(128,p 0x1524e622414834618830c2),(385,p 0x1324e61e39482c418820c2),(128,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step101338 : Forces 13 101 11 [1,2,0,8,0,5,0,7,9,0,4,6] [] Required := by
  refine splitGap ?_ step166246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166247⟩, True.intro⟩, step166248⟩, True.intro⟩, step166249⟩, True.intro⟩, True.intro⟩, step166250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50907 : Forces 13 101 10 [1,2,0,8,0,5,0,7,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101338
  decide +kernel

theorem step166251 : Forces 13 101 12 [1,2,0,8,0,5,0,7,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166252 : Forces 13 101 12 [1,2,11,8,0,5,0,7,0,9,4,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step166253 : Forces 13 101 12 [1,2,0,8,11,5,0,7,0,9,4,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step253454 : Forces 13 101 13 [1,2,0,8,0,5,11,7,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253455 : Forces 13 101 13 [1,2,12,8,0,5,11,7,0,9,4,6] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step404119 : Forces 13 101 15 [1,2,0,8,12,5,11,7,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404120 : Forces 13 101 15 [1,2,14,8,12,5,11,7,0,9,4,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step404121 : Forces 13 101 15 [1,2,0,8,12,5,11,7,14,9,4,6] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step349366 : Forces 13 101 14 [1,2,0,8,12,5,11,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step404119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253456 : Forces 13 101 13 [1,2,0,8,12,5,11,7,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349366
  decide +kernel

theorem step253457 : Forces 13 101 13 [1,2,0,8,0,5,11,7,12,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step166254 : Forces 13 101 12 [1,2,0,8,0,5,11,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step253454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253455⟩, True.intro⟩, step253456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166255 : Forces 13 101 12 [1,2,0,8,0,5,0,7,11,9,4,6] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101339 : Forces 13 101 11 [1,2,0,8,0,5,0,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step166251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166252⟩, True.intro⟩, step166253⟩, True.intro⟩, step166254⟩, True.intro⟩, step166255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50908 : Forces 13 101 10 [1,2,0,8,0,5,0,7,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101339
  decide +kernel

theorem step22643 : Forces 13 101 9 [1,2,0,8,0,5,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step50903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50904⟩, True.intro⟩, step50905⟩, True.intro⟩, step50906⟩, True.intro⟩, step50907⟩, step50908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50909 : Forces 13 101 10 [1,2,0,0,8,5,0,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50910 : Forces 13 101 10 [1,2,9,0,8,5,0,7,0,0,4,6] [] Required := by
  refine priced 10002 [(488,p 0x1964b4a0992730939478c41862083102),(1219,p 0xca64a504473982908),(1220,p 0x2e992940739c2108),(244,p 0x94a439ce)] ?_
  decide +kernel

theorem step50911 : Forces 13 101 10 [1,2,0,9,8,5,0,7,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step50912 : Forces 13 101 10 [1,2,0,0,8,5,9,7,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166256 : Forces 13 101 12 [1,2,0,0,8,5,0,7,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166257 : Forces 13 101 12 [1,2,11,0,8,5,0,7,9,0,4,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166258 : Forces 13 101 12 [1,2,0,11,8,5,0,7,9,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0xc98a48c520a94730939441c834618830c2),(227,p 0xc98a48c520992730839439c834618830c2),(114,p 0x32529244839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166259 : Forces 13 101 12 [1,2,0,0,8,5,11,7,9,0,4,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step166260 : Forces 13 101 12 [1,2,0,0,8,5,0,7,9,11,4,6] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step101340 : Forces 13 101 11 [1,2,0,0,8,5,0,7,9,0,4,6] [] Required := by
  refine splitGap ?_ step166256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166257⟩, step166258⟩, True.intro⟩, True.intro⟩, step166259⟩, True.intro⟩, True.intro⟩, step166260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50913 : Forces 13 101 10 [1,2,0,0,8,5,0,7,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101340
  decide +kernel

theorem step50914 : Forces 13 101 10 [1,2,0,0,8,5,0,7,0,9,4,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22644 : Forces 13 101 9 [1,2,0,0,8,5,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step50909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50910⟩, step50911⟩, True.intro⟩, True.intro⟩, step50912⟩, True.intro⟩, step50913⟩, step50914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50915 : Forces 13 101 10 [1,2,0,0,0,5,8,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step50916 : Forces 13 101 10 [1,2,9,0,0,5,8,7,0,0,4,6] [] Required := by
  refine priced 10001 [(1429,p 0x195494a04a4e25261e58841842082102),(1428,p 0x65325281a2908)] ?_
  decide +kernel

theorem step166261 : Forces 13 101 12 [1,2,0,9,0,5,8,7,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166262 : Forces 13 101 12 [1,2,11,9,0,5,8,7,0,0,4,6] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step166263 : Forces 13 101 12 [1,2,0,9,11,5,8,7,0,0,4,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step166264 : Forces 13 101 12 [1,2,0,9,0,5,8,7,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166265 : Forces 13 101 12 [1,2,0,9,0,5,8,7,0,11,4,6] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101341 : Forces 13 101 11 [1,2,0,9,0,5,8,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step166261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166262⟩, True.intro⟩, step166263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166264⟩, step166265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50917 : Forces 13 101 10 [1,2,0,9,0,5,8,7,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101341
  decide +kernel

theorem step50918 : Forces 13 101 10 [1,2,0,0,9,5,8,7,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50919 : Forces 13 101 10 [1,2,0,0,0,5,8,7,9,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50920 : Forces 13 101 10 [1,2,0,0,0,5,8,7,0,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22645 : Forces 13 101 9 [1,2,0,0,0,5,8,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step50915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50916⟩, step50917⟩, step50918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50919⟩, step50920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50921 : Forces 13 101 10 [1,2,0,0,0,5,0,7,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50922 : Forces 13 101 10 [1,2,9,0,0,5,0,7,8,0,4,6] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step50923 : Forces 13 101 10 [1,2,0,9,0,5,0,7,8,0,4,6] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step166266 : Forces 13 101 12 [1,2,0,0,9,5,0,7,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166267 : Forces 13 101 12 [1,2,11,0,9,5,0,7,8,0,4,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166268 : Forces 13 101 12 [1,2,0,11,9,5,0,7,8,0,4,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step166269 : Forces 13 101 12 [1,2,0,0,9,5,11,7,8,0,4,6] [] Required := by
  refine priced 10002 [(667,p 0x64c52462902d4714a30f34618830c2),(166,p 0x19314916a40d24418820c2),(334,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166270 : Forces 13 101 12 [1,2,0,0,9,5,0,7,8,11,4,6] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101342 : Forces 13 101 11 [1,2,0,0,9,5,0,7,8,0,4,6] [] Required := by
  refine splitGap ?_ step166266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166267⟩, step166268⟩, True.intro⟩, True.intro⟩, step166269⟩, True.intro⟩, True.intro⟩, step166270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50924 : Forces 13 101 10 [1,2,0,0,9,5,0,7,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101342
  decide +kernel

theorem step50925 : Forces 13 101 10 [1,2,0,0,0,5,9,7,8,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50926 : Forces 13 101 10 [1,2,0,0,0,5,0,7,8,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22646 : Forces 13 101 9 [1,2,0,0,0,5,0,7,8,0,4,6] [] Required := by
  refine splitGap ?_ step50921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50922⟩, step50923⟩, step50924⟩, True.intro⟩, step50925⟩, True.intro⟩, True.intro⟩, step50926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50927 : Forces 13 101 10 [1,2,0,0,0,5,0,7,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50928 : Forces 13 101 10 [1,2,9,0,0,5,0,7,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step166271 : Forces 13 101 12 [1,2,0,9,0,5,0,7,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166272 : Forces 13 101 12 [1,2,11,9,0,5,0,7,0,8,4,6] [] Required := by
  refine priced 10001 [(345,p 0x1931282649cc4472903146),(345,p 0xc96941120e61e3148),(1034,p 0xb92941120e61e3148)] ?_
  decide +kernel

theorem step349367 : Forces 13 101 14 [1,2,0,9,11,5,0,7,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349368 : Forces 13 101 14 [1,2,13,9,11,5,0,7,0,8,4,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step349369 : Forces 13 101 14 [1,2,0,9,11,5,13,7,0,8,4,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step349370 : Forces 13 101 14 [1,2,0,9,11,5,0,7,13,8,4,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step253458 : Forces 13 101 13 [1,2,0,9,11,5,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step349367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349369⟩, True.intro⟩, step349370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166273 : Forces 13 101 12 [1,2,0,9,11,5,0,7,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253458
  decide +kernel

theorem step166274 : Forces 13 101 12 [1,2,0,9,0,5,11,7,0,8,4,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step166275 : Forces 13 101 12 [1,2,0,9,0,5,0,7,11,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step101343 : Forces 13 101 11 [1,2,0,9,0,5,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step166271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166272⟩, True.intro⟩, step166273⟩, True.intro⟩, step166274⟩, True.intro⟩, step166275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50929 : Forces 13 101 10 [1,2,0,9,0,5,0,7,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101343
  decide +kernel

theorem step166276 : Forces 13 101 12 [1,2,0,0,9,5,0,7,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166277 : Forces 13 101 12 [1,2,11,0,9,5,0,7,0,8,4,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step349371 : Forces 13 101 14 [1,2,0,11,9,5,0,7,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349372 : Forces 13 101 14 [1,2,13,11,9,5,0,7,0,8,4,6] [] Required := by
  refine priced 10004 [(541,p 0x64c4a0992730839439c8),(270,p 0x2a4a5044839839ca),(1892,p 0x1325281e39cc)] ?_
  decide +kernel

theorem step349373 : Forces 13 101 14 [1,2,0,11,9,5,13,7,0,8,4,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step349374 : Forces 13 101 14 [1,2,0,11,9,5,0,7,13,8,4,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step253459 : Forces 13 101 13 [1,2,0,11,9,5,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step349371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349373⟩, True.intro⟩, step349374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166278 : Forces 13 101 12 [1,2,0,11,9,5,0,7,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253459
  decide +kernel

theorem step166279 : Forces 13 101 12 [1,2,0,0,9,5,11,7,0,8,4,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step166280 : Forces 13 101 12 [1,2,0,0,9,5,0,7,11,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step101344 : Forces 13 101 11 [1,2,0,0,9,5,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step166276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166277⟩, step166278⟩, True.intro⟩, True.intro⟩, step166279⟩, True.intro⟩, step166280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50930 : Forces 13 101 10 [1,2,0,0,9,5,0,7,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101344
  decide +kernel

theorem step50931 : Forces 13 101 10 [1,2,0,0,0,5,9,7,0,8,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a5034b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step50932 : Forces 13 101 10 [1,2,0,0,0,5,0,7,9,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22647 : Forces 13 101 9 [1,2,0,0,0,5,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step50927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50928⟩, step50929⟩, step50930⟩, True.intro⟩, step50931⟩, True.intro⟩, step50932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10570 : Forces 13 101 8 [1,2,0,0,0,5,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step22641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22642⟩, step22643⟩, step22644⟩, True.intro⟩, step22645⟩, True.intro⟩, step22646⟩, step22647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22648 : Forces 13 101 9 [1,2,0,0,0,5,0,0,7,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22649 : Forces 13 101 9 [1,2,8,0,0,5,0,0,7,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step50933 : Forces 13 101 10 [1,2,0,8,0,5,0,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50934 : Forces 13 101 10 [1,2,9,8,0,5,0,0,7,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step50935 : Forces 13 101 10 [1,2,0,8,9,5,0,0,7,0,4,6] [] Required := by
  refine priced 10002 [(139,p 0x19314932b94730939441c834618830c2),(417,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step50936 : Forces 13 101 10 [1,2,0,8,0,5,9,0,7,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step50937 : Forces 13 101 10 [1,2,0,8,0,5,0,9,7,0,4,6] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step50938 : Forces 13 101 10 [1,2,0,8,0,5,0,0,7,9,4,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step22650 : Forces 13 101 9 [1,2,0,8,0,5,0,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step50933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50934⟩, True.intro⟩, step50935⟩, True.intro⟩, step50936⟩, step50937⟩, True.intro⟩, step50938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50939 : Forces 13 101 10 [1,2,0,0,8,5,0,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50940 : Forces 13 101 10 [1,2,9,0,8,5,0,0,7,0,4,6] [] Required := by
  refine priced 10001 [(455,p 0x19314932a92730839478c41862083102),(454,p 0x1931492e990730739468a41852082902),(1818,p 0x294a2239ce)] ?_
  decide +kernel

theorem step50941 : Forces 13 101 10 [1,2,0,9,8,5,0,0,7,0,4,6] [] Required := by
  refine priced 10002 [(667,p 0x19314932a92730939439c834618830c2),(666,p 0xc96a49344739839ca1c318818c2)] ?_
  decide +kernel

theorem step166281 : Forces 13 101 12 [1,2,0,0,8,5,9,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166282 : Forces 13 101 12 [1,2,11,0,8,5,9,0,7,0,4,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step253460 : Forces 13 101 13 [1,2,0,11,8,5,9,0,7,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253461 : Forces 13 101 13 [1,2,12,11,8,5,9,0,7,0,4,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step253462 : Forces 13 101 13 [1,2,0,11,8,5,9,12,7,0,4,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step253463 : Forces 13 101 13 [1,2,0,11,8,5,9,0,7,12,4,6] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step166283 : Forces 13 101 12 [1,2,0,11,8,5,9,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step253460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253462⟩, True.intro⟩, step253463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166284 : Forces 13 101 12 [1,2,0,0,8,5,9,11,7,0,4,6] [] Required := by
  refine priced 10002 [(667,p 0x64c52462902d4714a30f34618830c2),(166,p 0x19314916a40d24418820c2),(334,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166285 : Forces 13 101 12 [1,2,0,0,8,5,9,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step101345 : Forces 13 101 11 [1,2,0,0,8,5,9,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step166281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166282⟩, step166283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166284⟩, True.intro⟩, step166285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50942 : Forces 13 101 10 [1,2,0,0,8,5,9,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101345
  decide +kernel

theorem step166286 : Forces 13 101 12 [1,2,0,0,8,5,0,9,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166287 : Forces 13 101 12 [1,2,11,0,8,5,0,9,7,0,4,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166288 : Forces 13 101 12 [1,2,0,11,8,5,0,9,7,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0xc98a48c520a94730939441c834618830c2),(227,p 0xc98a48c520992730839439c834618830c2),(114,p 0x32529244839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166289 : Forces 13 101 12 [1,2,0,0,8,5,11,9,7,0,4,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step166290 : Forces 13 101 12 [1,2,0,0,8,5,0,9,7,11,4,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step101346 : Forces 13 101 11 [1,2,0,0,8,5,0,9,7,0,4,6] [] Required := by
  refine splitGap ?_ step166286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166287⟩, step166288⟩, True.intro⟩, True.intro⟩, step166289⟩, True.intro⟩, True.intro⟩, step166290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50943 : Forces 13 101 10 [1,2,0,0,8,5,0,9,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101346
  decide +kernel

theorem step50944 : Forces 13 101 10 [1,2,0,0,8,5,0,0,7,9,4,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22651 : Forces 13 101 9 [1,2,0,0,8,5,0,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step50939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50940⟩, step50941⟩, True.intro⟩, True.intro⟩, step50942⟩, step50943⟩, True.intro⟩, step50944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50945 : Forces 13 101 10 [1,2,0,0,0,5,8,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50946 : Forces 13 101 10 [1,2,9,0,0,5,8,0,7,0,4,6] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(714,p 0x16a51321071a2108),(714,p 0x21081a2108)] ?_
  decide +kernel

theorem step50947 : Forces 13 101 10 [1,2,0,9,0,5,8,0,7,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step166291 : Forces 13 101 12 [1,2,0,0,9,5,8,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166292 : Forces 13 101 12 [1,2,11,0,9,5,8,0,7,0,4,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step166293 : Forces 13 101 12 [1,2,0,11,9,5,8,0,7,0,4,6] [] Required := by
  refine priced 10002 [(196,p 0xc98a49931071683094144a083c718838c2),(196,p 0x64c524a928389418420a24418820c2),(981,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step166294 : Forces 13 101 12 [1,2,0,0,9,5,8,11,7,0,4,6] [] Required := by
  refine priced 10002 [(667,p 0x64c52462902d4714a30f34618830c2),(166,p 0x19314916a40d24418820c2),(334,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166295 : Forces 13 101 12 [1,2,0,0,9,5,8,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step101347 : Forces 13 101 11 [1,2,0,0,9,5,8,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step166291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166292⟩, step166293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166294⟩, True.intro⟩, step166295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50948 : Forces 13 101 10 [1,2,0,0,9,5,8,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101347
  decide +kernel

theorem step50949 : Forces 13 101 10 [1,2,0,0,0,5,8,9,7,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50950 : Forces 13 101 10 [1,2,0,0,0,5,8,0,7,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22652 : Forces 13 101 9 [1,2,0,0,0,5,8,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step50945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50946⟩, step50947⟩, step50948⟩, True.intro⟩, True.intro⟩, step50949⟩, True.intro⟩, step50950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50951 : Forces 13 101 10 [1,2,0,0,0,5,0,8,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50952 : Forces 13 101 10 [1,2,9,0,0,5,0,8,7,0,4,6] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step50953 : Forces 13 101 10 [1,2,0,9,0,5,0,8,7,0,4,6] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step166296 : Forces 13 101 12 [1,2,0,0,9,5,0,8,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166297 : Forces 13 101 12 [1,2,11,0,9,5,0,8,7,0,4,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166298 : Forces 13 101 12 [1,2,0,11,9,5,0,8,7,0,4,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step166299 : Forces 13 101 12 [1,2,0,0,9,5,11,8,7,0,4,6] [] Required := by
  refine priced 10002 [(667,p 0x64c52462902d4714a30f34618830c2),(166,p 0x19314916a40d24418820c2),(334,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166300 : Forces 13 101 12 [1,2,0,0,9,5,0,8,7,11,4,6] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101348 : Forces 13 101 11 [1,2,0,0,9,5,0,8,7,0,4,6] [] Required := by
  refine splitGap ?_ step166296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166297⟩, step166298⟩, True.intro⟩, True.intro⟩, step166299⟩, True.intro⟩, True.intro⟩, step166300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50954 : Forces 13 101 10 [1,2,0,0,9,5,0,8,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101348
  decide +kernel

theorem step50955 : Forces 13 101 10 [1,2,0,0,0,5,9,8,7,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50956 : Forces 13 101 10 [1,2,0,0,0,5,0,8,7,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22653 : Forces 13 101 9 [1,2,0,0,0,5,0,8,7,0,4,6] [] Required := by
  refine splitGap ?_ step50951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50952⟩, step50953⟩, step50954⟩, True.intro⟩, step50955⟩, True.intro⟩, True.intro⟩, step50956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22654 : Forces 13 101 9 [1,2,0,0,0,5,0,0,7,8,4,6] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10571 : Forces 13 101 8 [1,2,0,0,0,5,0,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step22648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22649⟩, step22650⟩, step22651⟩, True.intro⟩, step22652⟩, step22653⟩, True.intro⟩, step22654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22655 : Forces 13 101 9 [1,2,0,0,0,5,0,0,0,7,4,6] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22656 : Forces 13 101 9 [1,2,8,0,0,5,0,0,0,7,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22657 : Forces 13 101 9 [1,2,0,8,0,5,0,0,0,7,4,6] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step50957 : Forces 13 101 10 [1,2,0,0,8,5,0,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step50958 : Forces 13 101 10 [1,2,9,0,8,5,0,0,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step50959 : Forces 13 101 10 [1,2,0,9,8,5,0,0,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step50960 : Forces 13 101 10 [1,2,0,0,8,5,9,0,0,7,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step253464 : Forces 13 101 13 [1,2,0,0,8,5,0,9,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253465 : Forces 13 101 13 [1,2,12,0,8,5,0,9,0,7,4,6] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step404122 : Forces 13 101 15 [1,2,0,12,8,5,0,9,0,7,4,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step404123 : Forces 13 101 15 [1,2,14,12,8,5,0,9,0,7,4,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step432259 : Forces 13 101 16 [1,2,0,12,8,5,14,9,0,7,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432260 : Forces 13 101 16 [1,2,15,12,8,5,14,9,0,7,4,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444548 : Forces 13 101 17 [1,2,0,12,8,5,14,9,15,7,4,6] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444549 : Forces 13 101 17 [1,2,16,12,8,5,14,9,15,7,4,6] [] Required := by
  refine collision 2 6 7 12 41 ?_
  decide +kernel

theorem step432261 : Forces 13 101 16 [1,2,0,12,8,5,14,9,15,7,4,6] [] Required := by
  refine splitGap ?_ step444548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404124 : Forces 13 101 15 [1,2,0,12,8,5,14,9,0,7,4,6] [] Required := by
  refine splitGap ?_ step432259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404125 : Forces 13 101 15 [1,2,0,12,8,5,0,9,14,7,4,6] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step349375 : Forces 13 101 14 [1,2,0,12,8,5,0,9,0,7,4,6] [] Required := by
  refine splitGap ?_ step404122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404124⟩, True.intro⟩, step404125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253466 : Forces 13 101 13 [1,2,0,12,8,5,0,9,0,7,4,6] [] Required := by
  refine advance 4 6 ?_ step349375
  decide +kernel

theorem step253467 : Forces 13 101 13 [1,2,0,0,8,5,12,9,0,7,4,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step253468 : Forces 13 101 13 [1,2,0,0,8,5,0,9,12,7,4,6] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step166301 : Forces 13 101 12 [1,2,0,0,8,5,0,9,0,7,4,6] [] Required := by
  refine splitGap ?_ step253464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253465⟩, step253466⟩, True.intro⟩, True.intro⟩, step253467⟩, True.intro⟩, step253468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101349 : Forces 13 101 11 [1,2,0,0,8,5,0,9,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166301
  decide +kernel

theorem step50961 : Forces 13 101 10 [1,2,0,0,8,5,0,9,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101349
  decide +kernel

theorem step50962 : Forces 13 101 10 [1,2,0,0,8,5,0,0,9,7,4,6] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22658 : Forces 13 101 9 [1,2,0,0,8,5,0,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step50957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50958⟩, step50959⟩, True.intro⟩, True.intro⟩, step50960⟩, step50961⟩, step50962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22659 : Forces 13 101 9 [1,2,0,0,0,5,8,0,0,7,4,6] [] Required := by
  refine priced 10001 [(556,p 0x1954941c420c3cd24418820c2),(555,p 0x174c841c420c3cd24418820c2),(556,p 0xaa2420e3491c318818c2),(555,p 0x9a2420e3491c318818c2),(2222,p 0x132108162108)] ?_
  decide +kernel

theorem step50963 : Forces 13 101 10 [1,2,0,0,0,5,0,8,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50964 : Forces 13 101 10 [1,2,9,0,0,5,0,8,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step50965 : Forces 13 101 10 [1,2,0,9,0,5,0,8,0,7,4,6] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step253469 : Forces 13 101 13 [1,2,0,0,9,5,0,8,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253470 : Forces 13 101 13 [1,2,12,0,9,5,0,8,0,7,4,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step349376 : Forces 13 101 14 [1,2,0,12,9,5,0,8,0,7,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349377 : Forces 13 101 14 [1,2,13,12,9,5,0,8,0,7,4,6] [] Required := by
  refine priced 10004 [(541,p 0x64c4a0992730839439c8),(270,p 0x2a4a5044839839ca),(1892,p 0x1325281e39cc)] ?_
  decide +kernel

theorem step349378 : Forces 13 101 14 [1,2,0,12,9,5,13,8,0,7,4,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step349379 : Forces 13 101 14 [1,2,0,12,9,5,0,8,13,7,4,6] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step253471 : Forces 13 101 13 [1,2,0,12,9,5,0,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step349376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349378⟩, True.intro⟩, step349379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253472 : Forces 13 101 13 [1,2,0,0,9,5,12,8,0,7,4,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step253473 : Forces 13 101 13 [1,2,0,0,9,5,0,8,12,7,4,6] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step166302 : Forces 13 101 12 [1,2,0,0,9,5,0,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step253469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253470⟩, step253471⟩, True.intro⟩, True.intro⟩, step253472⟩, True.intro⟩, step253473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101350 : Forces 13 101 11 [1,2,0,0,9,5,0,8,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166302
  decide +kernel

theorem step50966 : Forces 13 101 10 [1,2,0,0,9,5,0,8,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101350
  decide +kernel

theorem step50967 : Forces 13 101 10 [1,2,0,0,0,5,9,8,0,7,4,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step50968 : Forces 13 101 10 [1,2,0,0,0,5,0,8,9,7,4,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step22660 : Forces 13 101 9 [1,2,0,0,0,5,0,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step50963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50964⟩, step50965⟩, step50966⟩, True.intro⟩, step50967⟩, True.intro⟩, step50968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22661 : Forces 13 101 9 [1,2,0,0,0,5,0,0,8,7,4,6] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10572 : Forces 13 101 8 [1,2,0,0,0,5,0,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step22655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22656⟩, step22657⟩, step22658⟩, True.intro⟩, step22659⟩, step22660⟩, step22661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4248 : Forces 13 101 7 [1,2,0,0,0,0,5,0,0,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4249 : Forces 13 101 7 [1,2,6,0,0,0,5,0,0,0,4,0] [] Required := by
  refine priced 5 [(1,p 0x3263166574c941c89e58841842082102)] ?_
  decide +kernel

end Pure13L101
