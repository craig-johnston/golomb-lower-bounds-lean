import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23194 : Forces 13 101 9 [1,2,0,5,0,0,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step23195 : Forces 13 101 9 [1,2,8,5,0,0,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51816 : Forces 13 101 10 [1,2,0,5,8,0,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step51817 : Forces 13 101 10 [1,2,9,5,8,0,0,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step168820 : Forces 13 101 12 [1,2,0,5,8,9,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168821 : Forces 13 101 12 [1,2,11,5,8,9,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step256280 : Forces 13 101 13 [1,2,0,5,8,9,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256281 : Forces 13 101 13 [1,2,12,5,8,9,11,0,7,0,6,4] [] Required := by
  refine collision 0 4 5 7 20 ?_
  decide +kernel

theorem step256282 : Forces 13 101 13 [1,2,0,5,8,9,11,12,7,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step256283 : Forces 13 101 13 [1,2,0,5,8,9,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step168822 : Forces 13 101 12 [1,2,0,5,8,9,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256282⟩, True.intro⟩, step256283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256284 : Forces 13 101 13 [1,2,0,5,8,9,0,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256285 : Forces 13 101 13 [1,2,12,5,8,9,0,11,7,0,6,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step256286 : Forces 13 101 13 [1,2,0,5,8,9,12,11,7,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step256287 : Forces 13 101 13 [1,2,0,5,8,9,0,11,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step168823 : Forces 13 101 12 [1,2,0,5,8,9,0,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step256284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256286⟩, True.intro⟩, True.intro⟩, step256287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168824 : Forces 13 101 12 [1,2,0,5,8,9,0,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step102826 : Forces 13 101 11 [1,2,0,5,8,9,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step168820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168822⟩, step168823⟩, True.intro⟩, step168824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51818 : Forces 13 101 10 [1,2,0,5,8,9,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102826
  decide +kernel

theorem step168825 : Forces 13 101 12 [1,2,0,5,8,0,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168826 : Forces 13 101 12 [1,2,11,5,8,0,9,0,7,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step256288 : Forces 13 101 13 [1,2,0,5,8,11,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256289 : Forces 13 101 13 [1,2,12,5,8,11,9,0,7,0,6,4] [] Required := by
  refine collision 0 4 5 7 20 ?_
  decide +kernel

theorem step256290 : Forces 13 101 13 [1,2,0,5,8,11,9,12,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step256291 : Forces 13 101 13 [1,2,0,5,8,11,9,0,7,12,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step168827 : Forces 13 101 12 [1,2,0,5,8,11,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256290⟩, True.intro⟩, step256291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168828 : Forces 13 101 12 [1,2,0,5,8,0,9,11,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step168829 : Forces 13 101 12 [1,2,0,5,8,0,9,0,7,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step102827 : Forces 13 101 11 [1,2,0,5,8,0,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step168825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168826⟩, True.intro⟩, True.intro⟩, step168827⟩, True.intro⟩, step168828⟩, True.intro⟩, step168829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51819 : Forces 13 101 10 [1,2,0,5,8,0,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102827
  decide +kernel

theorem step51820 : Forces 13 101 10 [1,2,0,5,8,0,0,9,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step51821 : Forces 13 101 10 [1,2,0,5,8,0,0,0,7,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x65544731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step23196 : Forces 13 101 9 [1,2,0,5,8,0,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step51816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51817⟩, True.intro⟩, True.intro⟩, step51818⟩, step51819⟩, step51820⟩, True.intro⟩, step51821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51822 : Forces 13 101 10 [1,2,0,5,0,8,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51823 : Forces 13 101 10 [1,2,9,5,0,8,0,0,7,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step168830 : Forces 13 101 12 [1,2,0,5,9,8,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168831 : Forces 13 101 12 [1,2,11,5,9,8,0,0,7,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256292 : Forces 13 101 13 [1,2,0,5,9,8,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256293 : Forces 13 101 13 [1,2,12,5,9,8,11,0,7,0,6,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step256294 : Forces 13 101 13 [1,2,0,5,9,8,11,12,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step256295 : Forces 13 101 13 [1,2,0,5,9,8,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step168832 : Forces 13 101 12 [1,2,0,5,9,8,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256294⟩, True.intro⟩, step256295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256296 : Forces 13 101 13 [1,2,0,5,9,8,0,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256297 : Forces 13 101 13 [1,2,12,5,9,8,0,11,7,0,6,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step350318 : Forces 13 101 14 [1,2,0,5,9,8,12,11,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350319 : Forces 13 101 14 [1,2,13,5,9,8,12,11,7,0,6,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step350320 : Forces 13 101 14 [1,2,0,5,9,8,12,11,7,13,6,4] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step256298 : Forces 13 101 13 [1,2,0,5,9,8,12,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step350318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256299 : Forces 13 101 13 [1,2,0,5,9,8,0,11,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step168833 : Forces 13 101 12 [1,2,0,5,9,8,0,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step256296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256298⟩, True.intro⟩, True.intro⟩, step256299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168834 : Forces 13 101 12 [1,2,0,5,9,8,0,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step102828 : Forces 13 101 11 [1,2,0,5,9,8,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step168830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168832⟩, step168833⟩, True.intro⟩, step168834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51824 : Forces 13 101 10 [1,2,0,5,9,8,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102828
  decide +kernel

theorem step168835 : Forces 13 101 12 [1,2,0,5,0,8,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168836 : Forces 13 101 12 [1,2,11,5,0,8,9,0,7,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step256300 : Forces 13 101 13 [1,2,0,5,11,8,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256301 : Forces 13 101 13 [1,2,12,5,11,8,9,0,7,0,6,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step256302 : Forces 13 101 13 [1,2,0,5,11,8,9,12,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step256303 : Forces 13 101 13 [1,2,0,5,11,8,9,0,7,12,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step168837 : Forces 13 101 12 [1,2,0,5,11,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256302⟩, True.intro⟩, step256303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256304 : Forces 13 101 13 [1,2,0,5,0,8,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256305 : Forces 13 101 13 [1,2,12,5,0,8,9,11,7,0,6,4] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step256306 : Forces 13 101 13 [1,2,0,5,12,8,9,11,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step256307 : Forces 13 101 13 [1,2,0,5,0,8,9,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step168838 : Forces 13 101 12 [1,2,0,5,0,8,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step256304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256305⟩, True.intro⟩, step256306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168839 : Forces 13 101 12 [1,2,0,5,0,8,9,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102829 : Forces 13 101 11 [1,2,0,5,0,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step168835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168836⟩, True.intro⟩, step168837⟩, True.intro⟩, True.intro⟩, step168838⟩, True.intro⟩, step168839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51825 : Forces 13 101 10 [1,2,0,5,0,8,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102829
  decide +kernel

theorem step168840 : Forces 13 101 12 [1,2,0,5,0,8,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168841 : Forces 13 101 12 [1,2,11,5,0,8,0,9,7,0,6,4] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step168842 : Forces 13 101 12 [1,2,0,5,11,8,0,9,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step256308 : Forces 13 101 13 [1,2,0,5,0,8,11,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256309 : Forces 13 101 13 [1,2,12,5,0,8,11,9,7,0,6,4] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step256310 : Forces 13 101 13 [1,2,0,5,12,8,11,9,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step256311 : Forces 13 101 13 [1,2,0,5,0,8,11,9,7,12,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step168843 : Forces 13 101 12 [1,2,0,5,0,8,11,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step256308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256309⟩, True.intro⟩, step256310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168844 : Forces 13 101 12 [1,2,0,5,0,8,0,9,7,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102830 : Forces 13 101 11 [1,2,0,5,0,8,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step168840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168841⟩, True.intro⟩, step168842⟩, True.intro⟩, step168843⟩, True.intro⟩, True.intro⟩, step168844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51826 : Forces 13 101 10 [1,2,0,5,0,8,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102830
  decide +kernel

theorem step168845 : Forces 13 101 12 [1,2,0,5,0,8,0,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168846 : Forces 13 101 12 [1,2,11,5,0,8,0,0,7,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step168847 : Forces 13 101 12 [1,2,0,5,11,8,0,0,7,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step168848 : Forces 13 101 12 [1,2,0,5,0,8,11,0,7,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step168849 : Forces 13 101 12 [1,2,0,5,0,8,0,11,7,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102831 : Forces 13 101 11 [1,2,0,5,0,8,0,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step168845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168846⟩, True.intro⟩, step168847⟩, True.intro⟩, step168848⟩, step168849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51827 : Forces 13 101 10 [1,2,0,5,0,8,0,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step102831
  decide +kernel

theorem step23197 : Forces 13 101 9 [1,2,0,5,0,8,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step51822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51823⟩, True.intro⟩, step51824⟩, True.intro⟩, step51825⟩, step51826⟩, True.intro⟩, step51827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51828 : Forces 13 101 10 [1,2,0,5,0,0,8,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51829 : Forces 13 101 10 [1,2,9,5,0,0,8,0,7,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step168850 : Forces 13 101 12 [1,2,0,5,9,0,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168851 : Forces 13 101 12 [1,2,11,5,9,0,8,0,7,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256312 : Forces 13 101 13 [1,2,0,5,9,11,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256313 : Forces 13 101 13 [1,2,12,5,9,11,8,0,7,0,6,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step256314 : Forces 13 101 13 [1,2,0,5,9,11,8,12,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step256315 : Forces 13 101 13 [1,2,0,5,9,11,8,0,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168852 : Forces 13 101 12 [1,2,0,5,9,11,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256314⟩, True.intro⟩, step256315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168853 : Forces 13 101 12 [1,2,0,5,9,0,8,11,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step256316 : Forces 13 101 13 [1,2,0,5,9,0,8,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256317 : Forces 13 101 13 [1,2,12,5,9,0,8,0,7,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256318 : Forces 13 101 13 [1,2,0,5,9,12,8,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step256319 : Forces 13 101 13 [1,2,0,5,9,0,8,12,7,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168854 : Forces 13 101 12 [1,2,0,5,9,0,8,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step256316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256317⟩, True.intro⟩, True.intro⟩, step256318⟩, True.intro⟩, step256319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102832 : Forces 13 101 11 [1,2,0,5,9,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step168850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168851⟩, True.intro⟩, True.intro⟩, step168852⟩, True.intro⟩, step168853⟩, True.intro⟩, step168854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51830 : Forces 13 101 10 [1,2,0,5,9,0,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102832
  decide +kernel

theorem step168855 : Forces 13 101 12 [1,2,0,5,0,9,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168856 : Forces 13 101 12 [1,2,11,5,0,9,8,0,7,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step256320 : Forces 13 101 13 [1,2,0,5,11,9,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256321 : Forces 13 101 13 [1,2,12,5,11,9,8,0,7,0,6,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step256322 : Forces 13 101 13 [1,2,0,5,11,9,8,12,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step256323 : Forces 13 101 13 [1,2,0,5,11,9,8,0,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168857 : Forces 13 101 12 [1,2,0,5,11,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256322⟩, True.intro⟩, step256323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256324 : Forces 13 101 13 [1,2,0,5,0,9,8,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256325 : Forces 13 101 13 [1,2,12,5,0,9,8,11,7,0,6,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step256326 : Forces 13 101 13 [1,2,0,5,12,9,8,11,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256327 : Forces 13 101 13 [1,2,0,5,0,9,8,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step168858 : Forces 13 101 12 [1,2,0,5,0,9,8,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step256324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256325⟩, True.intro⟩, step256326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168859 : Forces 13 101 12 [1,2,0,5,0,9,8,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102833 : Forces 13 101 11 [1,2,0,5,0,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step168855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168856⟩, True.intro⟩, step168857⟩, True.intro⟩, True.intro⟩, step168858⟩, True.intro⟩, step168859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51831 : Forces 13 101 10 [1,2,0,5,0,9,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102833
  decide +kernel

theorem step168860 : Forces 13 101 12 [1,2,0,5,0,0,8,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168861 : Forces 13 101 12 [1,2,11,5,0,0,8,9,7,0,6,4] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step168862 : Forces 13 101 12 [1,2,0,5,11,0,8,9,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step256328 : Forces 13 101 13 [1,2,0,5,0,11,8,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256329 : Forces 13 101 13 [1,2,12,5,0,11,8,9,7,0,6,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step256330 : Forces 13 101 13 [1,2,0,5,12,11,8,9,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step256331 : Forces 13 101 13 [1,2,0,5,0,11,8,9,7,12,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step168863 : Forces 13 101 12 [1,2,0,5,0,11,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step256328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256329⟩, True.intro⟩, step256330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168864 : Forces 13 101 12 [1,2,0,5,0,0,8,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102834 : Forces 13 101 11 [1,2,0,5,0,0,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step168860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168861⟩, True.intro⟩, step168862⟩, step168863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51832 : Forces 13 101 10 [1,2,0,5,0,0,8,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102834
  decide +kernel

theorem step51833 : Forces 13 101 10 [1,2,0,5,0,0,8,0,7,9,6,4] [] Required := by
  refine priced 10002 [(476,p 0x64a41c99e39482c518828c2),(476,p 0x54941c89e314824418820c2),(477,p 0x54941c79e314824418820c2),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step23198 : Forces 13 101 9 [1,2,0,5,0,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step51828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51829⟩, True.intro⟩, step51830⟩, step51831⟩, True.intro⟩, step51832⟩, True.intro⟩, step51833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51834 : Forces 13 101 10 [1,2,0,5,0,0,0,8,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step51835 : Forces 13 101 10 [1,2,9,5,0,0,0,8,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step51836 : Forces 13 101 10 [1,2,0,5,9,0,0,8,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168865 : Forces 13 101 12 [1,2,0,5,0,9,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168866 : Forces 13 101 12 [1,2,11,5,0,9,0,8,7,0,6,4] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step256332 : Forces 13 101 13 [1,2,0,5,11,9,0,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256333 : Forces 13 101 13 [1,2,12,5,11,9,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256334 : Forces 13 101 13 [1,2,0,5,11,9,12,8,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step256335 : Forces 13 101 13 [1,2,0,5,11,9,0,8,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168867 : Forces 13 101 12 [1,2,0,5,11,9,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step256332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256334⟩, True.intro⟩, True.intro⟩, step256335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256336 : Forces 13 101 13 [1,2,0,5,0,9,11,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256337 : Forces 13 101 13 [1,2,12,5,0,9,11,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256338 : Forces 13 101 13 [1,2,0,5,12,9,11,8,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256339 : Forces 13 101 13 [1,2,0,5,0,9,11,8,7,12,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step168868 : Forces 13 101 12 [1,2,0,5,0,9,11,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step256336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256337⟩, True.intro⟩, step256338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168869 : Forces 13 101 12 [1,2,0,5,0,9,0,8,7,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102835 : Forces 13 101 11 [1,2,0,5,0,9,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step168865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168866⟩, True.intro⟩, step168867⟩, True.intro⟩, step168868⟩, True.intro⟩, True.intro⟩, step168869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51837 : Forces 13 101 10 [1,2,0,5,0,9,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102835
  decide +kernel

theorem step168870 : Forces 13 101 12 [1,2,0,5,0,0,9,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168871 : Forces 13 101 12 [1,2,11,5,0,0,9,8,7,0,6,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step168872 : Forces 13 101 12 [1,2,0,5,11,0,9,8,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step256340 : Forces 13 101 13 [1,2,0,5,0,11,9,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256341 : Forces 13 101 13 [1,2,12,5,0,11,9,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256342 : Forces 13 101 13 [1,2,0,5,12,11,9,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step256343 : Forces 13 101 13 [1,2,0,5,0,11,9,8,7,12,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step168873 : Forces 13 101 12 [1,2,0,5,0,11,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step256340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256341⟩, True.intro⟩, step256342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168874 : Forces 13 101 12 [1,2,0,5,0,0,9,8,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102836 : Forces 13 101 11 [1,2,0,5,0,0,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step168870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168871⟩, True.intro⟩, step168872⟩, step168873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51838 : Forces 13 101 10 [1,2,0,5,0,0,9,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102836
  decide +kernel

theorem step51839 : Forces 13 101 10 [1,2,0,5,0,0,0,8,7,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23199 : Forces 13 101 9 [1,2,0,5,0,0,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step51834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51835⟩, True.intro⟩, step51836⟩, step51837⟩, step51838⟩, True.intro⟩, True.intro⟩, step51839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23200 : Forces 13 101 9 [1,2,0,5,0,0,0,0,7,8,6,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10723 : Forces 13 101 8 [1,2,0,5,0,0,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step23194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23195⟩, True.intro⟩, step23196⟩, step23197⟩, step23198⟩, step23199⟩, True.intro⟩, step23200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23201 : Forces 13 101 9 [1,2,0,5,0,0,0,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step23202 : Forces 13 101 9 [1,2,8,5,0,0,0,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step23203 : Forces 13 101 9 [1,2,0,5,8,0,0,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step51840 : Forces 13 101 10 [1,2,0,5,0,8,0,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51841 : Forces 13 101 10 [1,2,9,5,0,8,0,0,0,7,6,4] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step51842 : Forces 13 101 10 [1,2,0,5,9,8,0,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step51843 : Forces 13 101 10 [1,2,0,5,0,8,9,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step168875 : Forces 13 101 12 [1,2,0,5,0,8,0,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168876 : Forces 13 101 12 [1,2,11,5,0,8,0,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step256344 : Forces 13 101 13 [1,2,0,5,11,8,0,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256345 : Forces 13 101 13 [1,2,12,5,11,8,0,9,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step404524 : Forces 13 101 15 [1,2,0,5,11,8,12,9,0,7,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404525 : Forces 13 101 15 [1,2,14,5,11,8,12,9,0,7,6,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404526 : Forces 13 101 15 [1,2,0,5,11,8,12,9,14,7,6,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step350321 : Forces 13 101 14 [1,2,0,5,11,8,12,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step404524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256346 : Forces 13 101 13 [1,2,0,5,11,8,12,9,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350321
  decide +kernel

theorem step256347 : Forces 13 101 13 [1,2,0,5,11,8,0,9,12,7,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step168877 : Forces 13 101 12 [1,2,0,5,11,8,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step256344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256346⟩, True.intro⟩, step256347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256348 : Forces 13 101 13 [1,2,0,5,0,8,11,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256349 : Forces 13 101 13 [1,2,12,5,0,8,11,9,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step256350 : Forces 13 101 13 [1,2,0,5,12,8,11,9,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step256351 : Forces 13 101 13 [1,2,0,5,0,8,11,9,12,7,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step168878 : Forces 13 101 12 [1,2,0,5,0,8,11,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step256348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256349⟩, True.intro⟩, step256350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168879 : Forces 13 101 12 [1,2,0,5,0,8,0,9,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102837 : Forces 13 101 11 [1,2,0,5,0,8,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step168875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168876⟩, True.intro⟩, step168877⟩, True.intro⟩, step168878⟩, True.intro⟩, step168879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51844 : Forces 13 101 10 [1,2,0,5,0,8,0,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step102837
  decide +kernel

theorem step51845 : Forces 13 101 10 [1,2,0,5,0,8,0,0,9,7,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step23204 : Forces 13 101 9 [1,2,0,5,0,8,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step51840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51841⟩, True.intro⟩, step51842⟩, True.intro⟩, step51843⟩, step51844⟩, step51845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51846 : Forces 13 101 10 [1,2,0,5,0,0,8,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51847 : Forces 13 101 10 [1,2,9,5,0,0,8,0,0,7,6,4] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step168880 : Forces 13 101 12 [1,2,0,5,9,0,8,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168881 : Forces 13 101 12 [1,2,11,5,9,0,8,0,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step256352 : Forces 13 101 13 [1,2,0,5,9,11,8,0,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step256353 : Forces 13 101 13 [1,2,12,5,9,11,8,0,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step256354 : Forces 13 101 13 [1,2,0,5,9,11,8,12,0,7,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step256355 : Forces 13 101 13 [1,2,0,5,9,11,8,0,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168882 : Forces 13 101 12 [1,2,0,5,9,11,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step256352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256354⟩, step256355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256356 : Forces 13 101 13 [1,2,0,5,9,0,8,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256357 : Forces 13 101 13 [1,2,12,5,9,0,8,11,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step432450 : Forces 13 101 16 [1,2,0,5,9,12,8,11,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432451 : Forces 13 101 16 [1,2,15,5,9,12,8,11,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432452 : Forces 13 101 16 [1,2,0,5,9,12,8,11,15,7,6,4] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step404527 : Forces 13 101 15 [1,2,0,5,9,12,8,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step432450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350322 : Forces 13 101 14 [1,2,0,5,9,12,8,11,0,7,6,4] [] Required := by
  refine advance 3 5 ?_ step404527
  decide +kernel

theorem step256358 : Forces 13 101 13 [1,2,0,5,9,12,8,11,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350322
  decide +kernel

theorem step256359 : Forces 13 101 13 [1,2,0,5,9,0,8,11,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step168883 : Forces 13 101 12 [1,2,0,5,9,0,8,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step256356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256357⟩, True.intro⟩, True.intro⟩, step256358⟩, True.intro⟩, True.intro⟩, step256359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168884 : Forces 13 101 12 [1,2,0,5,9,0,8,0,11,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step102838 : Forces 13 101 11 [1,2,0,5,9,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step168880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168881⟩, True.intro⟩, True.intro⟩, step168882⟩, True.intro⟩, step168883⟩, step168884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51848 : Forces 13 101 10 [1,2,0,5,9,0,8,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step102838
  decide +kernel

theorem step51849 : Forces 13 101 10 [1,2,0,5,0,9,8,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step51850 : Forces 13 101 10 [1,2,0,5,0,0,8,9,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step168885 : Forces 13 101 12 [1,2,0,5,0,0,8,0,9,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step168886 : Forces 13 101 12 [1,2,11,5,0,0,8,0,9,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step168887 : Forces 13 101 12 [1,2,0,5,11,0,8,0,9,7,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step168888 : Forces 13 101 12 [1,2,0,5,0,11,8,0,9,7,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step168889 : Forces 13 101 12 [1,2,0,5,0,0,8,11,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102839 : Forces 13 101 11 [1,2,0,5,0,0,8,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step168885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168886⟩, True.intro⟩, step168887⟩, step168888⟩, True.intro⟩, step168889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51851 : Forces 13 101 10 [1,2,0,5,0,0,8,0,9,7,6,4] [] Required := by
  refine advance 10 12 ?_ step102839
  decide +kernel

theorem step23205 : Forces 13 101 9 [1,2,0,5,0,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step51846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51847⟩, True.intro⟩, step51848⟩, step51849⟩, True.intro⟩, step51850⟩, step51851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51852 : Forces 13 101 10 [1,2,0,5,0,0,0,8,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51853 : Forces 13 101 10 [1,2,9,5,0,0,0,8,0,7,6,4] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step168890 : Forces 13 101 12 [1,2,0,5,9,0,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step168891 : Forces 13 101 12 [1,2,11,5,9,0,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step256360 : Forces 13 101 13 [1,2,0,5,9,11,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256361 : Forces 13 101 13 [1,2,12,5,9,11,0,8,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step256362 : Forces 13 101 13 [1,2,0,5,9,11,12,8,0,7,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step256363 : Forces 13 101 13 [1,2,0,5,9,11,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168892 : Forces 13 101 12 [1,2,0,5,9,11,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256362⟩, True.intro⟩, step256363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256364 : Forces 13 101 13 [1,2,0,5,9,0,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256365 : Forces 13 101 13 [1,2,12,5,9,0,11,8,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step432453 : Forces 13 101 16 [1,2,0,5,9,12,11,8,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432454 : Forces 13 101 16 [1,2,15,5,9,12,11,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432455 : Forces 13 101 16 [1,2,0,5,9,12,11,8,15,7,6,4] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step404528 : Forces 13 101 15 [1,2,0,5,9,12,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step432453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350323 : Forces 13 101 14 [1,2,0,5,9,12,11,8,0,7,6,4] [] Required := by
  refine advance 3 5 ?_ step404528
  decide +kernel

theorem step256366 : Forces 13 101 13 [1,2,0,5,9,12,11,8,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350323
  decide +kernel

theorem step256367 : Forces 13 101 13 [1,2,0,5,9,0,11,8,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step168893 : Forces 13 101 12 [1,2,0,5,9,0,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256365⟩, True.intro⟩, True.intro⟩, step256366⟩, True.intro⟩, True.intro⟩, step256367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168894 : Forces 13 101 12 [1,2,0,5,9,0,0,8,11,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step102840 : Forces 13 101 11 [1,2,0,5,9,0,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step168890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168891⟩, True.intro⟩, True.intro⟩, step168892⟩, step168893⟩, True.intro⟩, step168894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51854 : Forces 13 101 10 [1,2,0,5,9,0,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step102840
  decide +kernel

theorem step168895 : Forces 13 101 12 [1,2,0,5,0,9,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168896 : Forces 13 101 12 [1,2,11,5,0,9,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step256368 : Forces 13 101 13 [1,2,0,5,11,9,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256369 : Forces 13 101 13 [1,2,12,5,11,9,0,8,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step256370 : Forces 13 101 13 [1,2,0,5,11,9,12,8,0,7,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step256371 : Forces 13 101 13 [1,2,0,5,11,9,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168897 : Forces 13 101 12 [1,2,0,5,11,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256370⟩, True.intro⟩, step256371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256372 : Forces 13 101 13 [1,2,0,5,0,9,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256373 : Forces 13 101 13 [1,2,12,5,0,9,11,8,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step256374 : Forces 13 101 13 [1,2,0,5,12,9,11,8,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step256375 : Forces 13 101 13 [1,2,0,5,0,9,11,8,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step168898 : Forces 13 101 12 [1,2,0,5,0,9,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256373⟩, True.intro⟩, step256374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168899 : Forces 13 101 12 [1,2,0,5,0,9,0,8,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102841 : Forces 13 101 11 [1,2,0,5,0,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step168895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168896⟩, True.intro⟩, step168897⟩, True.intro⟩, step168898⟩, True.intro⟩, step168899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51855 : Forces 13 101 10 [1,2,0,5,0,9,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step102841
  decide +kernel

theorem step51856 : Forces 13 101 10 [1,2,0,5,0,0,9,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step51857 : Forces 13 101 10 [1,2,0,5,0,0,0,8,9,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23206 : Forces 13 101 9 [1,2,0,5,0,0,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step51852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51853⟩, True.intro⟩, step51854⟩, step51855⟩, step51856⟩, True.intro⟩, step51857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23207 : Forces 13 101 9 [1,2,0,5,0,0,0,0,8,7,6,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10724 : Forces 13 101 8 [1,2,0,5,0,0,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step23201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23202⟩, True.intro⟩, step23203⟩, step23204⟩, step23205⟩, step23206⟩, step23207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4302 : Forces 13 101 7 [1,2,0,0,5,0,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step4303 : Forces 13 101 7 [1,2,6,0,5,0,0,0,0,0,0,4] [] Required := by
  refine priced 9999 [(139,p 0x196596554c831478c41862083102),(139,p 0x196595554c831478c41862082902),(416,p 0x1965955544831468a41852082902),(278,p 0x196554d13c631448841842082102),(1667,p 0x6554d13c63182108),(555,p 0x32aa689e318c),(834,p 0xaa689e318c)] ?_
  decide +kernel

theorem step4304 : Forces 13 101 7 [1,2,0,6,5,0,0,0,0,0,0,4] [] Required := by
  refine priced 10005 [(152,p 0x196596554c8314418834618830c2),(151,p 0x1965965544831441882c518828c2),(152,p 0x1965965544831439882c518828c2),(151,p 0x196595d344831439882c518828c2),(455,p 0x1965955344731439882c518828c2),(909,p 0x32aa689e318c),(151,p 0x64a52889e318c)] ?_
  decide +kernel

end Pure13L101
