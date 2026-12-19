import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93921 : Forces 13 101 10 [3,1,0,0,0,6,0,0,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93922 : Forces 13 101 10 [3,1,9,0,0,6,0,0,8,0,2,5] [] Required := by
  refine priced 10001 [(1667,p 0x192d492688e730d2c420c2104),(1666,p 0x14a5111ce7162108),(1667,p 0x111ce7162108),(1667,p 0x44739c294a)] ?_
  decide +kernel

theorem step157821 : Forces 13 101 11 [3,1,0,9,0,6,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157822 : Forces 13 101 11 [3,1,10,9,0,6,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step240813 : Forces 13 101 12 [3,1,0,9,10,6,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240814 : Forces 13 101 12 [3,1,11,9,10,6,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step336301 : Forces 13 101 13 [3,1,0,9,10,6,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336302 : Forces 13 101 13 [3,1,12,9,10,6,11,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step397359 : Forces 13 101 14 [3,1,0,9,10,6,11,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397360 : Forces 13 101 14 [3,1,13,9,10,6,11,12,8,0,2,5] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step397361 : Forces 13 101 14 [3,1,0,9,10,6,11,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336303 : Forces 13 101 13 [3,1,0,9,10,6,11,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step397359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336304 : Forces 13 101 13 [3,1,0,9,10,6,11,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240815 : Forces 13 101 12 [3,1,0,9,10,6,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336303⟩, True.intro⟩, step336304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240816 : Forces 13 101 12 [3,1,0,9,10,6,0,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step240817 : Forces 13 101 12 [3,1,0,9,10,6,0,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step157823 : Forces 13 101 11 [3,1,0,9,10,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240815⟩, step240816⟩, True.intro⟩, step240817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240818 : Forces 13 101 12 [3,1,0,9,0,6,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240819 : Forces 13 101 12 [3,1,11,9,0,6,10,0,8,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step336305 : Forces 13 101 13 [3,1,0,9,11,6,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336306 : Forces 13 101 13 [3,1,12,9,11,6,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336307 : Forces 13 101 13 [3,1,0,9,11,6,10,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336308 : Forces 13 101 13 [3,1,0,9,11,6,10,0,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step240820 : Forces 13 101 12 [3,1,0,9,11,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336307⟩, True.intro⟩, step336308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336309 : Forces 13 101 13 [3,1,0,9,0,6,10,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336310 : Forces 13 101 13 [3,1,12,9,0,6,10,11,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step336311 : Forces 13 101 13 [3,1,0,9,12,6,10,11,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336312 : Forces 13 101 13 [3,1,0,9,0,6,10,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240821 : Forces 13 101 12 [3,1,0,9,0,6,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step336309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336310⟩, True.intro⟩, step336311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240822 : Forces 13 101 12 [3,1,0,9,0,6,10,0,8,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157824 : Forces 13 101 11 [3,1,0,9,0,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240819⟩, True.intro⟩, step240820⟩, True.intro⟩, True.intro⟩, step240821⟩, True.intro⟩, step240822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240823 : Forces 13 101 12 [3,1,0,9,0,6,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240824 : Forces 13 101 12 [3,1,11,9,0,6,0,10,8,0,2,5] [] Required := by
  refine priced 10004 [(455,p 0xc98a48c520a9273111ca40c51862883142),(1363,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step336313 : Forces 13 101 13 [3,1,0,9,11,6,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336314 : Forces 13 101 13 [3,1,12,9,11,6,0,10,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step336315 : Forces 13 101 13 [3,1,0,9,11,6,12,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336316 : Forces 13 101 13 [3,1,0,9,11,6,0,10,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step240825 : Forces 13 101 12 [3,1,0,9,11,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336315⟩, True.intro⟩, True.intro⟩, step336316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336317 : Forces 13 101 13 [3,1,0,9,0,6,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336318 : Forces 13 101 13 [3,1,12,9,0,6,11,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step336319 : Forces 13 101 13 [3,1,0,9,12,6,11,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step336320 : Forces 13 101 13 [3,1,0,9,0,6,11,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step240826 : Forces 13 101 12 [3,1,0,9,0,6,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336318⟩, True.intro⟩, step336319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240827 : Forces 13 101 12 [3,1,0,9,0,6,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157825 : Forces 13 101 11 [3,1,0,9,0,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step240823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240824⟩, True.intro⟩, step240825⟩, True.intro⟩, step240826⟩, True.intro⟩, True.intro⟩, step240827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157826 : Forces 13 101 11 [3,1,0,9,0,6,0,0,8,10,2,5] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93923 : Forces 13 101 10 [3,1,0,9,0,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157822⟩, True.intro⟩, step157823⟩, True.intro⟩, step157824⟩, step157825⟩, True.intro⟩, step157826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157827 : Forces 13 101 11 [3,1,0,0,9,6,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step157828 : Forces 13 101 11 [3,1,10,0,9,6,0,0,8,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5a9444739c2108),(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step240828 : Forces 13 101 12 [3,1,0,10,9,6,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240829 : Forces 13 101 12 [3,1,11,10,9,6,0,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step336321 : Forces 13 101 13 [3,1,0,10,9,6,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336322 : Forces 13 101 13 [3,1,12,10,9,6,11,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step397362 : Forces 13 101 14 [3,1,0,10,9,6,11,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397363 : Forces 13 101 14 [3,1,13,10,9,6,11,12,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step397364 : Forces 13 101 14 [3,1,0,10,9,6,11,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336323 : Forces 13 101 13 [3,1,0,10,9,6,11,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step397362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336324 : Forces 13 101 13 [3,1,0,10,9,6,11,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240830 : Forces 13 101 12 [3,1,0,10,9,6,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336323⟩, True.intro⟩, step336324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240831 : Forces 13 101 12 [3,1,0,10,9,6,0,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step240832 : Forces 13 101 12 [3,1,0,10,9,6,0,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step157829 : Forces 13 101 11 [3,1,0,10,9,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240830⟩, step240831⟩, True.intro⟩, step240832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240833 : Forces 13 101 12 [3,1,0,0,9,6,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240834 : Forces 13 101 12 [3,1,11,0,9,6,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step336325 : Forces 13 101 13 [3,1,0,11,9,6,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336326 : Forces 13 101 13 [3,1,12,11,9,6,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336327 : Forces 13 101 13 [3,1,0,11,9,6,10,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336328 : Forces 13 101 13 [3,1,0,11,9,6,10,0,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step240835 : Forces 13 101 12 [3,1,0,11,9,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336327⟩, True.intro⟩, step336328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336329 : Forces 13 101 13 [3,1,0,0,9,6,10,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336330 : Forces 13 101 13 [3,1,12,0,9,6,10,11,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336331 : Forces 13 101 13 [3,1,0,12,9,6,10,11,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336332 : Forces 13 101 13 [3,1,0,0,9,6,10,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240836 : Forces 13 101 12 [3,1,0,0,9,6,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step336329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336330⟩, step336331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240837 : Forces 13 101 12 [3,1,0,0,9,6,10,0,8,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step157830 : Forces 13 101 11 [3,1,0,0,9,6,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240834⟩, step240835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240836⟩, True.intro⟩, step240837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240838 : Forces 13 101 12 [3,1,0,0,9,6,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240839 : Forces 13 101 12 [3,1,11,0,9,6,0,10,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step336333 : Forces 13 101 13 [3,1,0,11,9,6,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336334 : Forces 13 101 13 [3,1,12,11,9,6,0,10,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step336335 : Forces 13 101 13 [3,1,0,11,9,6,12,10,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336336 : Forces 13 101 13 [3,1,0,11,9,6,0,10,8,12,2,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step240840 : Forces 13 101 12 [3,1,0,11,9,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336335⟩, True.intro⟩, True.intro⟩, step336336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336337 : Forces 13 101 13 [3,1,0,0,9,6,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429635 : Forces 13 101 15 [3,1,12,0,9,6,11,10,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429636 : Forces 13 101 15 [3,1,12,14,9,6,11,10,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step429637 : Forces 13 101 15 [3,1,12,0,9,6,11,10,8,14,2,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step397365 : Forces 13 101 14 [3,1,12,0,9,6,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step429635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336338 : Forces 13 101 13 [3,1,12,0,9,6,11,10,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397365
  decide +kernel

theorem step336339 : Forces 13 101 13 [3,1,0,12,9,6,11,10,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336340 : Forces 13 101 13 [3,1,0,0,9,6,11,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step240841 : Forces 13 101 12 [3,1,0,0,9,6,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336338⟩, step336339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240842 : Forces 13 101 12 [3,1,0,0,9,6,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157831 : Forces 13 101 11 [3,1,0,0,9,6,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step240838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240839⟩, step240840⟩, True.intro⟩, True.intro⟩, step240841⟩, True.intro⟩, True.intro⟩, step240842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157832 : Forces 13 101 11 [3,1,0,0,9,6,0,0,8,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93924 : Forces 13 101 10 [3,1,0,0,9,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157828⟩, step157829⟩, True.intro⟩, True.intro⟩, step157830⟩, step157831⟩, True.intro⟩, step157832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157833 : Forces 13 101 11 [3,1,0,0,0,6,9,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157834 : Forces 13 101 11 [3,1,10,0,0,6,9,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step240843 : Forces 13 101 12 [3,1,0,10,0,6,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240844 : Forces 13 101 12 [3,1,11,10,0,6,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336341 : Forces 13 101 13 [3,1,0,10,11,6,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336342 : Forces 13 101 13 [3,1,12,10,11,6,9,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step336343 : Forces 13 101 13 [3,1,0,10,11,6,9,12,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336344 : Forces 13 101 13 [3,1,0,10,11,6,9,0,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step240845 : Forces 13 101 12 [3,1,0,10,11,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336343⟩, True.intro⟩, step336344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336345 : Forces 13 101 13 [3,1,0,10,0,6,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336346 : Forces 13 101 13 [3,1,12,10,0,6,9,11,8,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step336347 : Forces 13 101 13 [3,1,0,10,12,6,9,11,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336348 : Forces 13 101 13 [3,1,0,10,0,6,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240846 : Forces 13 101 12 [3,1,0,10,0,6,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step336345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336346⟩, True.intro⟩, step336347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240847 : Forces 13 101 12 [3,1,0,10,0,6,9,0,8,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157835 : Forces 13 101 11 [3,1,0,10,0,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240844⟩, True.intro⟩, step240845⟩, True.intro⟩, True.intro⟩, step240846⟩, True.intro⟩, step240847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240848 : Forces 13 101 12 [3,1,0,0,10,6,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240849 : Forces 13 101 12 [3,1,11,0,10,6,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336349 : Forces 13 101 13 [3,1,0,11,10,6,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336350 : Forces 13 101 13 [3,1,12,11,10,6,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step336351 : Forces 13 101 13 [3,1,0,11,10,6,9,12,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336352 : Forces 13 101 13 [3,1,0,11,10,6,9,0,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step240850 : Forces 13 101 12 [3,1,0,11,10,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336351⟩, True.intro⟩, step336352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336353 : Forces 13 101 13 [3,1,0,0,10,6,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336354 : Forces 13 101 13 [3,1,12,0,10,6,9,11,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step336355 : Forces 13 101 13 [3,1,0,12,10,6,9,11,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336356 : Forces 13 101 13 [3,1,0,0,10,6,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240851 : Forces 13 101 12 [3,1,0,0,10,6,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step336353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336354⟩, step336355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240852 : Forces 13 101 12 [3,1,0,0,10,6,9,0,8,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step157836 : Forces 13 101 11 [3,1,0,0,10,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240849⟩, step240850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240851⟩, True.intro⟩, step240852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240853 : Forces 13 101 12 [3,1,0,0,0,6,9,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240854 : Forces 13 101 12 [3,1,11,0,0,6,9,10,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336357 : Forces 13 101 13 [3,1,0,11,0,6,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336358 : Forces 13 101 13 [3,1,12,11,0,6,9,10,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step336359 : Forces 13 101 13 [3,1,0,11,12,6,9,10,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step336360 : Forces 13 101 13 [3,1,0,11,0,6,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240855 : Forces 13 101 12 [3,1,0,11,0,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336358⟩, True.intro⟩, step336359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336361 : Forces 13 101 13 [3,1,0,0,11,6,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336362 : Forces 13 101 13 [3,1,12,0,11,6,9,10,8,0,2,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step397366 : Forces 13 101 14 [3,1,0,12,11,6,9,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397367 : Forces 13 101 14 [3,1,13,12,11,6,9,10,8,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step397368 : Forces 13 101 14 [3,1,0,12,11,6,9,10,8,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336363 : Forces 13 101 13 [3,1,0,12,11,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step397366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336364 : Forces 13 101 13 [3,1,0,0,11,6,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240856 : Forces 13 101 12 [3,1,0,0,11,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336362⟩, step336363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240857 : Forces 13 101 12 [3,1,0,0,0,6,9,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157837 : Forces 13 101 11 [3,1,0,0,0,6,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step240853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240854⟩, step240855⟩, step240856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157838 : Forces 13 101 11 [3,1,0,0,0,6,9,0,8,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93925 : Forces 13 101 10 [3,1,0,0,0,6,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157834⟩, step157835⟩, step157836⟩, True.intro⟩, True.intro⟩, step157837⟩, True.intro⟩, step157838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157839 : Forces 13 101 11 [3,1,0,0,0,6,0,9,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157840 : Forces 13 101 11 [3,1,10,0,0,6,0,9,8,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x16a50f1ce61a2108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step240858 : Forces 13 101 12 [3,1,0,10,0,6,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240859 : Forces 13 101 12 [3,1,11,10,0,6,0,9,8,0,2,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step240860 : Forces 13 101 12 [3,1,0,10,11,6,0,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240861 : Forces 13 101 12 [3,1,0,10,0,6,11,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240862 : Forces 13 101 12 [3,1,0,10,0,6,0,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157841 : Forces 13 101 11 [3,1,0,10,0,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step240858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240859⟩, True.intro⟩, step240860⟩, True.intro⟩, step240861⟩, True.intro⟩, True.intro⟩, step240862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240863 : Forces 13 101 12 [3,1,0,0,10,6,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240864 : Forces 13 101 12 [3,1,11,0,10,6,0,9,8,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520992730839478c41862082902),(2000,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step336365 : Forces 13 101 13 [3,1,0,11,10,6,0,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336366 : Forces 13 101 13 [3,1,12,11,10,6,0,9,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step336367 : Forces 13 101 13 [3,1,0,11,10,6,12,9,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336368 : Forces 13 101 13 [3,1,0,11,10,6,0,9,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step240865 : Forces 13 101 12 [3,1,0,11,10,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step336365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336367⟩, True.intro⟩, True.intro⟩, step336368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240866 : Forces 13 101 12 [3,1,0,0,10,6,11,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240867 : Forces 13 101 12 [3,1,0,0,10,6,0,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157842 : Forces 13 101 11 [3,1,0,0,10,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step240863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240864⟩, step240865⟩, True.intro⟩, True.intro⟩, step240866⟩, True.intro⟩, True.intro⟩, step240867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240868 : Forces 13 101 12 [3,1,0,0,0,6,10,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240869 : Forces 13 101 12 [3,1,11,0,0,6,10,9,8,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step336369 : Forces 13 101 13 [3,1,0,11,0,6,10,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336370 : Forces 13 101 13 [3,1,12,11,0,6,10,9,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step397369 : Forces 13 101 14 [3,1,0,11,12,6,10,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397370 : Forces 13 101 14 [3,1,13,11,12,6,10,9,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397371 : Forces 13 101 14 [3,1,0,11,12,6,10,9,8,13,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step336371 : Forces 13 101 13 [3,1,0,11,12,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step397369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336372 : Forces 13 101 13 [3,1,0,11,0,6,10,9,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240870 : Forces 13 101 12 [3,1,0,11,0,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step336369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336370⟩, True.intro⟩, step336371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240871 : Forces 13 101 12 [3,1,0,0,11,6,10,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240872 : Forces 13 101 12 [3,1,0,0,0,6,10,9,8,11,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step157843 : Forces 13 101 11 [3,1,0,0,0,6,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step240868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240869⟩, step240870⟩, step240871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157844 : Forces 13 101 11 [3,1,0,0,0,6,0,9,8,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93926 : Forces 13 101 10 [3,1,0,0,0,6,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step157839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157840⟩, step157841⟩, step157842⟩, True.intro⟩, step157843⟩, True.intro⟩, True.intro⟩, step157844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93927 : Forces 13 101 10 [3,1,0,0,0,6,0,0,8,9,2,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45787 : Forces 13 101 9 [3,1,0,0,0,6,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step93921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93922⟩, step93923⟩, step93924⟩, True.intro⟩, step93925⟩, step93926⟩, True.intro⟩, step93927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45788 : Forces 13 101 9 [3,1,0,0,0,6,0,0,0,8,2,5] [] Required := by
  refine priced 10001 [(714,p 0x32ba241cc3cd24418820c2),(715,p 0x329a241cc3cd24418818c2),(714,p 0x269a239cc34b1c318818c2),(714,p 0x111ce7162108)] ?_
  decide +kernel

theorem step45789 : Forces 13 101 9 [3,1,0,0,0,0,6,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45790 : Forces 13 101 9 [3,1,8,0,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 9999 [(1333,p 0x6594c941c89e58a41852082102),(667,p 0x65344841c7962108),(1000,p 0x4d121071e294a)] ?_
  decide +kernel

end Pure13L101
