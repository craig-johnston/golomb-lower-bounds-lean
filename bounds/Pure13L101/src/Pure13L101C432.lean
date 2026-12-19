import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28087 : Forces 13 101 9 [1,4,0,0,0,7,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112809 : Forces 13 101 11 [1,4,8,0,0,7,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step112810 : Forces 13 101 11 [1,4,8,10,0,7,0,2,0,0,6,3] [] Required := by
  refine priced 4 [(1,p 0x32992941120e61a2948),(1,p 0x154c94a0294a)] ?_
  decide +kernel

theorem step180402 : Forces 13 101 12 [1,4,8,0,10,7,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180403 : Forces 13 101 12 [1,4,8,11,10,7,0,2,0,0,6,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180404 : Forces 13 101 12 [1,4,8,0,10,7,11,2,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step180405 : Forces 13 101 12 [1,4,8,0,10,7,0,2,11,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step180406 : Forces 13 101 12 [1,4,8,0,10,7,0,2,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step112811 : Forces 13 101 11 [1,4,8,0,10,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180403⟩, True.intro⟩, True.intro⟩, step180404⟩, True.intro⟩, step180405⟩, step180406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112812 : Forces 13 101 11 [1,4,8,0,0,7,10,2,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step112813 : Forces 13 101 11 [1,4,8,0,0,7,0,2,10,0,6,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step112814 : Forces 13 101 11 [1,4,8,0,0,7,0,2,0,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x992940839c6922106)] ?_
  decide +kernel

theorem step60249 : Forces 13 101 10 [1,4,8,0,0,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112810⟩, step112811⟩, True.intro⟩, step112812⟩, True.intro⟩, step112813⟩, step112814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28088 : Forces 13 101 9 [1,4,8,0,0,7,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60249
  decide +kernel

theorem step112815 : Forces 13 101 11 [1,4,0,8,0,7,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180407 : Forces 13 101 12 [1,4,10,8,0,7,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step180408 : Forces 13 101 12 [1,4,10,8,11,7,0,2,0,0,6,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step180409 : Forces 13 101 12 [1,4,10,8,0,7,11,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step268345 : Forces 13 101 13 [1,4,10,8,0,7,0,2,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step268346 : Forces 13 101 13 [1,4,10,8,12,7,0,2,11,0,6,3] [] Required := by
  refine priced 9999 [(333,p 0xc98a48c520b94730939441c8),(667,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step268347 : Forces 13 101 13 [1,4,10,8,0,7,12,2,11,0,6,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268348 : Forces 13 101 13 [1,4,10,8,0,7,0,2,11,12,6,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step180410 : Forces 13 101 12 [1,4,10,8,0,7,0,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step268345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268346⟩, True.intro⟩, step268347⟩, True.intro⟩, True.intro⟩, step268348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180411 : Forces 13 101 12 [1,4,10,8,0,7,0,2,0,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step112816 : Forces 13 101 11 [1,4,10,8,0,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180408⟩, True.intro⟩, step180409⟩, True.intro⟩, step180410⟩, step180411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180412 : Forces 13 101 12 [1,4,0,8,10,7,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180413 : Forces 13 101 12 [1,4,11,8,10,7,0,2,0,0,6,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180414 : Forces 13 101 12 [1,4,0,8,10,7,11,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step268349 : Forces 13 101 13 [1,4,0,8,10,7,0,2,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268350 : Forces 13 101 13 [1,4,12,8,10,7,0,2,11,0,6,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step268351 : Forces 13 101 13 [1,4,0,8,10,7,12,2,11,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step268352 : Forces 13 101 13 [1,4,0,8,10,7,0,2,11,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step180415 : Forces 13 101 12 [1,4,0,8,10,7,0,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step268349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268351⟩, True.intro⟩, True.intro⟩, step268352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180416 : Forces 13 101 12 [1,4,0,8,10,7,0,2,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step112817 : Forces 13 101 11 [1,4,0,8,10,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180414⟩, True.intro⟩, step180415⟩, step180416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180417 : Forces 13 101 12 [1,4,0,8,0,7,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180418 : Forces 13 101 12 [1,4,11,8,0,7,10,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step180419 : Forces 13 101 12 [1,4,0,8,11,7,10,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step408295 : Forces 13 101 15 [1,4,0,8,0,7,10,2,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408296 : Forces 13 101 15 [1,4,14,8,0,7,10,2,11,0,6,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step408297 : Forces 13 101 15 [1,4,0,8,14,7,10,2,11,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2)] ?_
  decide +kernel

theorem step408298 : Forces 13 101 15 [1,4,0,8,0,7,10,2,11,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step357857 : Forces 13 101 14 [1,4,0,8,0,7,10,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step408295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408296⟩, True.intro⟩, step408297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268353 : Forces 13 101 13 [1,4,0,8,0,7,10,2,11,0,6,3] [] Required := by
  refine advance 7 9 ?_ step357857
  decide +kernel

theorem step180420 : Forces 13 101 12 [1,4,0,8,0,7,10,2,11,0,6,3] [] Required := by
  refine advance 6 8 ?_ step268353
  decide +kernel

theorem step180421 : Forces 13 101 12 [1,4,0,8,0,7,10,2,0,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step112818 : Forces 13 101 11 [1,4,0,8,0,7,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180418⟩, True.intro⟩, step180419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180420⟩, step180421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180422 : Forces 13 101 12 [1,4,0,8,0,7,0,2,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357858 : Forces 13 101 14 [1,4,11,8,0,7,0,2,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step357859 : Forces 13 101 14 [1,4,11,8,13,7,0,2,10,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step357860 : Forces 13 101 14 [1,4,11,8,0,7,13,2,10,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step357861 : Forces 13 101 14 [1,4,11,8,0,7,0,2,10,13,6,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step268354 : Forces 13 101 13 [1,4,11,8,0,7,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step357858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357859⟩, True.intro⟩, step357860⟩, True.intro⟩, True.intro⟩, step357861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180423 : Forces 13 101 12 [1,4,11,8,0,7,0,2,10,0,6,3] [] Required := by
  refine advance 7 9 ?_ step268354
  decide +kernel

theorem step357862 : Forces 13 101 14 [1,4,0,8,11,7,0,2,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step357863 : Forces 13 101 14 [1,4,13,8,11,7,0,2,10,0,6,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step357864 : Forces 13 101 14 [1,4,0,8,11,7,13,2,10,0,6,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357865 : Forces 13 101 14 [1,4,0,8,11,7,0,2,10,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step268355 : Forces 13 101 13 [1,4,0,8,11,7,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step357862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357864⟩, True.intro⟩, True.intro⟩, step357865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180424 : Forces 13 101 12 [1,4,0,8,11,7,0,2,10,0,6,3] [] Required := by
  refine advance 7 9 ?_ step268355
  decide +kernel

theorem step408299 : Forces 13 101 15 [1,4,0,8,0,7,11,2,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408300 : Forces 13 101 15 [1,4,14,8,0,7,11,2,10,0,6,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step408301 : Forces 13 101 15 [1,4,0,8,14,7,11,2,10,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2)] ?_
  decide +kernel

theorem step408302 : Forces 13 101 15 [1,4,0,8,0,7,11,2,10,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step357866 : Forces 13 101 14 [1,4,0,8,0,7,11,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step408299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408300⟩, True.intro⟩, step408301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268356 : Forces 13 101 13 [1,4,0,8,0,7,11,2,10,0,6,3] [] Required := by
  refine advance 6 8 ?_ step357866
  decide +kernel

theorem step180425 : Forces 13 101 12 [1,4,0,8,0,7,11,2,10,0,6,3] [] Required := by
  refine advance 7 9 ?_ step268356
  decide +kernel

theorem step180426 : Forces 13 101 12 [1,4,0,8,0,7,0,2,10,11,6,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112819 : Forces 13 101 11 [1,4,0,8,0,7,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step180422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180423⟩, True.intro⟩, step180424⟩, True.intro⟩, step180425⟩, True.intro⟩, True.intro⟩, step180426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180427 : Forces 13 101 12 [1,4,0,8,0,7,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180428 : Forces 13 101 12 [1,4,11,8,0,7,0,2,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step180429 : Forces 13 101 12 [1,4,0,8,11,7,0,2,0,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step268357 : Forces 13 101 13 [1,4,0,8,0,7,11,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268358 : Forces 13 101 13 [1,4,12,8,0,7,11,2,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step268359 : Forces 13 101 13 [1,4,0,8,12,7,11,2,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step268360 : Forces 13 101 13 [1,4,0,8,0,7,11,2,12,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step180430 : Forces 13 101 12 [1,4,0,8,0,7,11,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step268357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268358⟩, True.intro⟩, step268359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180431 : Forces 13 101 12 [1,4,0,8,0,7,0,2,11,10,6,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112820 : Forces 13 101 11 [1,4,0,8,0,7,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180428⟩, True.intro⟩, step180429⟩, True.intro⟩, step180430⟩, True.intro⟩, step180431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60250 : Forces 13 101 10 [1,4,0,8,0,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112816⟩, True.intro⟩, step112817⟩, True.intro⟩, step112818⟩, True.intro⟩, step112819⟩, step112820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28089 : Forces 13 101 9 [1,4,0,8,0,7,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60250
  decide +kernel

theorem step112821 : Forces 13 101 11 [1,4,0,0,8,7,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112822 : Forces 13 101 11 [1,4,10,0,8,7,0,2,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step180432 : Forces 13 101 12 [1,4,0,10,8,7,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180433 : Forces 13 101 12 [1,4,11,10,8,7,0,2,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step180434 : Forces 13 101 12 [1,4,0,10,8,7,11,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step268361 : Forces 13 101 13 [1,4,0,10,8,7,0,2,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268362 : Forces 13 101 13 [1,4,12,10,8,7,0,2,11,0,6,3] [] Required := by
  refine priced 9999 [(333,p 0xc98a48c520b94730939441c8),(667,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step268363 : Forces 13 101 13 [1,4,0,10,8,7,12,2,11,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step268364 : Forces 13 101 13 [1,4,0,10,8,7,0,2,11,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step180435 : Forces 13 101 12 [1,4,0,10,8,7,0,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step268361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268363⟩, True.intro⟩, True.intro⟩, step268364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268365 : Forces 13 101 13 [1,4,0,10,8,7,0,2,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268366 : Forces 13 101 13 [1,4,12,10,8,7,0,2,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step357867 : Forces 13 101 14 [1,4,0,10,8,7,12,2,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step357868 : Forces 13 101 14 [1,4,13,10,8,7,12,2,0,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step357869 : Forces 13 101 14 [1,4,0,10,8,7,12,2,13,11,6,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step268367 : Forces 13 101 13 [1,4,0,10,8,7,12,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step357867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268368 : Forces 13 101 13 [1,4,0,10,8,7,0,2,12,11,6,3] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step180436 : Forces 13 101 12 [1,4,0,10,8,7,0,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step268365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268367⟩, True.intro⟩, step268368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112823 : Forces 13 101 11 [1,4,0,10,8,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180434⟩, True.intro⟩, step180435⟩, step180436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180437 : Forces 13 101 12 [1,4,0,0,8,7,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step180438 : Forces 13 101 12 [1,4,11,0,8,7,10,2,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step180439 : Forces 13 101 12 [1,4,0,11,8,7,10,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step180440 : Forces 13 101 12 [1,4,0,0,8,7,10,2,11,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step180441 : Forces 13 101 12 [1,4,0,0,8,7,10,2,0,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step112824 : Forces 13 101 11 [1,4,0,0,8,7,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180438⟩, step180439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180440⟩, step180441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180442 : Forces 13 101 12 [1,4,0,0,8,7,0,2,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step180443 : Forces 13 101 12 [1,4,11,0,8,7,0,2,10,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step357870 : Forces 13 101 14 [1,4,0,11,8,7,0,2,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step357871 : Forces 13 101 14 [1,4,13,11,8,7,0,2,10,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step357872 : Forces 13 101 14 [1,4,0,11,8,7,13,2,10,0,6,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step357873 : Forces 13 101 14 [1,4,0,11,8,7,0,2,10,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step268369 : Forces 13 101 13 [1,4,0,11,8,7,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step357870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357872⟩, True.intro⟩, True.intro⟩, step357873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180444 : Forces 13 101 12 [1,4,0,11,8,7,0,2,10,0,6,3] [] Required := by
  refine advance 7 9 ?_ step268369
  decide +kernel

theorem step180445 : Forces 13 101 12 [1,4,0,0,8,7,11,2,10,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step180446 : Forces 13 101 12 [1,4,0,0,8,7,0,2,10,11,6,3] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step112825 : Forces 13 101 11 [1,4,0,0,8,7,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step180442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180443⟩, step180444⟩, True.intro⟩, True.intro⟩, step180445⟩, True.intro⟩, True.intro⟩, step180446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180447 : Forces 13 101 12 [1,4,0,0,8,7,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180448 : Forces 13 101 12 [1,4,11,0,8,7,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180449 : Forces 13 101 12 [1,4,0,11,8,7,0,2,0,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step268370 : Forces 13 101 13 [1,4,0,0,8,7,11,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step268371 : Forces 13 101 13 [1,4,12,0,8,7,11,2,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step268372 : Forces 13 101 13 [1,4,0,12,8,7,11,2,0,10,6,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step268373 : Forces 13 101 13 [1,4,0,0,8,7,11,2,12,10,6,3] [] Required := by
  refine collision 4 8 8 11 28 ?_
  decide +kernel

theorem step180450 : Forces 13 101 12 [1,4,0,0,8,7,11,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step268370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268371⟩, step268372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180451 : Forces 13 101 12 [1,4,0,0,8,7,0,2,11,10,6,3] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step112826 : Forces 13 101 11 [1,4,0,0,8,7,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180448⟩, step180449⟩, True.intro⟩, True.intro⟩, step180450⟩, True.intro⟩, step180451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60251 : Forces 13 101 10 [1,4,0,0,8,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112822⟩, step112823⟩, True.intro⟩, True.intro⟩, step112824⟩, True.intro⟩, step112825⟩, step112826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28090 : Forces 13 101 9 [1,4,0,0,8,7,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60251
  decide +kernel

theorem step180452 : Forces 13 101 12 [1,4,0,0,0,7,8,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step180453 : Forces 13 101 12 [1,4,11,0,0,7,8,2,0,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step268374 : Forces 13 101 13 [1,4,0,11,0,7,8,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268375 : Forces 13 101 13 [1,4,12,11,0,7,8,2,0,0,6,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step357874 : Forces 13 101 14 [1,4,0,11,12,7,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357875 : Forces 13 101 14 [1,4,13,11,12,7,8,2,0,0,6,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step357876 : Forces 13 101 14 [1,4,0,11,12,7,8,2,13,0,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step357877 : Forces 13 101 14 [1,4,0,11,12,7,8,2,0,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step268376 : Forces 13 101 13 [1,4,0,11,12,7,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357876⟩, step357877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268377 : Forces 13 101 13 [1,4,0,11,0,7,8,2,12,0,6,3] [] Required := by
  refine priced 10004 [(465,p 0xc98a48c520628e294626414834618828c2),(233,p 0xc98a48c520628e29462241482c518828c2),(930,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step357878 : Forces 13 101 14 [1,4,0,11,0,7,8,2,0,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357879 : Forces 13 101 14 [1,4,13,11,0,7,8,2,0,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step408303 : Forces 13 101 15 [1,4,0,11,13,7,8,2,0,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408304 : Forces 13 101 15 [1,4,14,11,13,7,8,2,0,12,6,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step408305 : Forces 13 101 15 [1,4,0,11,13,7,8,2,14,12,6,3] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step357880 : Forces 13 101 14 [1,4,0,11,13,7,8,2,0,12,6,3] [] Required := by
  refine splitGap ?_ step408303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357881 : Forces 13 101 14 [1,4,0,11,0,7,8,2,13,12,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step268378 : Forces 13 101 13 [1,4,0,11,0,7,8,2,0,12,6,3] [] Required := by
  refine splitGap ?_ step357878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357879⟩, True.intro⟩, step357880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180454 : Forces 13 101 12 [1,4,0,11,0,7,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268375⟩, True.intro⟩, step268376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268377⟩, step268378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268379 : Forces 13 101 13 [1,4,0,0,11,7,8,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step268380 : Forces 13 101 13 [1,4,12,0,11,7,8,2,0,0,6,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step357882 : Forces 13 101 14 [1,4,0,12,11,7,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357883 : Forces 13 101 14 [1,4,13,12,11,7,8,2,0,0,6,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step357884 : Forces 13 101 14 [1,4,0,12,11,7,8,2,13,0,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step357885 : Forces 13 101 14 [1,4,0,12,11,7,8,2,0,13,6,3] [] Required := by
  refine priced 25 [(1,p 0x19312818938a4984a4a34518828c2),(5,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step268381 : Forces 13 101 13 [1,4,0,12,11,7,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357884⟩, step357885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268382 : Forces 13 101 13 [1,4,0,0,11,7,8,2,12,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x326292314818a3912c518828c2),(2,p 0xc94a48b24318818c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step268383 : Forces 13 101 13 [1,4,0,0,11,7,8,2,0,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step180455 : Forces 13 101 12 [1,4,0,0,11,7,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268380⟩, step268381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268382⟩, step268383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180456 : Forces 13 101 12 [1,4,0,0,0,7,8,2,11,0,6,3] [] Required := by
  refine priced 10003 [(122,p 0x19314918a40c51c628c4d344718838c2),(1098,p 0x64c524529044d24418820c2),(487,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step180457 : Forces 13 101 12 [1,4,0,0,0,7,8,2,0,11,6,3] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step112827 : Forces 13 101 11 [1,4,0,0,0,7,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180453⟩, step180454⟩, step180455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180456⟩, step180457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60252 : Forces 13 101 10 [1,4,0,0,0,7,8,2,0,0,6,3] [] Required := by
  refine advance 6 8 ?_ step112827
  decide +kernel

theorem step28091 : Forces 13 101 9 [1,4,0,0,0,7,8,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60252
  decide +kernel

theorem step180458 : Forces 13 101 12 [1,4,0,0,0,7,0,2,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step268384 : Forces 13 101 13 [1,4,11,0,0,7,0,2,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step357886 : Forces 13 101 14 [1,4,11,12,0,7,0,2,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408306 : Forces 13 101 15 [1,4,11,12,13,7,0,2,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408307 : Forces 13 101 15 [1,4,11,12,13,7,14,2,8,0,6,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step408308 : Forces 13 101 15 [1,4,11,12,13,7,0,2,8,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step357887 : Forces 13 101 14 [1,4,11,12,13,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step408306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408307⟩, True.intro⟩, True.intro⟩, step408308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357888 : Forces 13 101 14 [1,4,11,12,0,7,13,2,8,0,6,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step357889 : Forces 13 101 14 [1,4,11,12,0,7,0,2,8,13,6,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step268385 : Forces 13 101 13 [1,4,11,12,0,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step357886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357887⟩, True.intro⟩, step357888⟩, True.intro⟩, True.intro⟩, step357889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357890 : Forces 13 101 14 [1,4,11,0,12,7,0,2,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408309 : Forces 13 101 15 [1,4,11,13,12,7,0,2,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408310 : Forces 13 101 15 [1,4,11,13,12,7,14,2,8,0,6,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step408311 : Forces 13 101 15 [1,4,11,13,12,7,0,2,8,14,6,3] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step357891 : Forces 13 101 14 [1,4,11,13,12,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step408309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408310⟩, True.intro⟩, True.intro⟩, step408311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357892 : Forces 13 101 14 [1,4,11,0,12,7,13,2,8,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step357893 : Forces 13 101 14 [1,4,11,0,12,7,0,2,8,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step268386 : Forces 13 101 13 [1,4,11,0,12,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step357890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357891⟩, True.intro⟩, True.intro⟩, step357892⟩, True.intro⟩, True.intro⟩, step357893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268387 : Forces 13 101 13 [1,4,11,0,0,7,12,2,8,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629029472268841842082102),(4,p 0x162108)] ?_
  decide +kernel

theorem step268388 : Forces 13 101 13 [1,4,11,0,0,7,0,2,8,12,6,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step180459 : Forces 13 101 12 [1,4,11,0,0,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step268384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268385⟩, step268386⟩, True.intro⟩, step268387⟩, True.intro⟩, True.intro⟩, step268388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268389 : Forces 13 101 13 [1,4,0,11,0,7,0,2,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357894 : Forces 13 101 14 [1,4,12,11,0,7,0,2,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408312 : Forces 13 101 15 [1,4,12,11,13,7,0,2,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408313 : Forces 13 101 15 [1,4,12,11,13,7,14,2,8,0,6,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step408314 : Forces 13 101 15 [1,4,12,11,13,7,0,2,8,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step357895 : Forces 13 101 14 [1,4,12,11,13,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step408312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408313⟩, True.intro⟩, True.intro⟩, step408314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357896 : Forces 13 101 14 [1,4,12,11,0,7,13,2,8,0,6,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step357897 : Forces 13 101 14 [1,4,12,11,0,7,0,2,8,13,6,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step268390 : Forces 13 101 13 [1,4,12,11,0,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step357894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357895⟩, True.intro⟩, step357896⟩, True.intro⟩, True.intro⟩, step357897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357898 : Forces 13 101 14 [1,4,0,11,12,7,0,2,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step408315 : Forces 13 101 15 [1,4,13,11,12,7,0,2,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408316 : Forces 13 101 15 [1,4,13,11,12,7,14,2,8,0,6,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step408317 : Forces 13 101 15 [1,4,13,11,12,7,0,2,8,14,6,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step357899 : Forces 13 101 14 [1,4,13,11,12,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step408315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408316⟩, True.intro⟩, True.intro⟩, step408317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357900 : Forces 13 101 14 [1,4,0,11,12,7,13,2,8,0,6,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step357901 : Forces 13 101 14 [1,4,0,11,12,7,0,2,8,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step268391 : Forces 13 101 13 [1,4,0,11,12,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step357898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357900⟩, True.intro⟩, True.intro⟩, step357901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268392 : Forces 13 101 13 [1,4,0,11,0,7,12,2,8,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step268393 : Forces 13 101 13 [1,4,0,11,0,7,0,2,8,12,6,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step180460 : Forces 13 101 12 [1,4,0,11,0,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step268389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268390⟩, True.intro⟩, step268391⟩, True.intro⟩, step268392⟩, True.intro⟩, True.intro⟩, step268393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268394 : Forces 13 101 13 [1,4,0,0,11,7,0,2,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step357902 : Forces 13 101 14 [1,4,12,0,11,7,0,2,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408318 : Forces 13 101 15 [1,4,12,13,11,7,0,2,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408319 : Forces 13 101 15 [1,4,12,13,11,7,14,2,8,0,6,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step408320 : Forces 13 101 15 [1,4,12,13,11,7,0,2,8,14,6,3] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step357903 : Forces 13 101 14 [1,4,12,13,11,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step408318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408319⟩, True.intro⟩, True.intro⟩, step408320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408321 : Forces 13 101 15 [1,4,12,0,11,7,13,2,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408322 : Forces 13 101 15 [1,4,12,14,11,7,13,2,8,0,6,3] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step408323 : Forces 13 101 15 [1,4,12,0,11,7,13,2,8,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step357904 : Forces 13 101 14 [1,4,12,0,11,7,13,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step408321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357905 : Forces 13 101 14 [1,4,12,0,11,7,0,2,8,13,6,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step268395 : Forces 13 101 13 [1,4,12,0,11,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step357902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357903⟩, True.intro⟩, True.intro⟩, step357904⟩, True.intro⟩, True.intro⟩, step357905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357906 : Forces 13 101 14 [1,4,0,12,11,7,0,2,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step357907 : Forces 13 101 14 [1,4,13,12,11,7,0,2,8,0,6,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step357908 : Forces 13 101 14 [1,4,0,12,11,7,13,2,8,0,6,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step357909 : Forces 13 101 14 [1,4,0,12,11,7,0,2,8,13,6,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step268396 : Forces 13 101 13 [1,4,0,12,11,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step357906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357908⟩, True.intro⟩, True.intro⟩, step357909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268397 : Forces 13 101 13 [1,4,0,0,11,7,12,2,8,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38d24418820c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step268398 : Forces 13 101 13 [1,4,0,0,11,7,0,2,8,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step180461 : Forces 13 101 12 [1,4,0,0,11,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step268394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268395⟩, step268396⟩, True.intro⟩, True.intro⟩, step268397⟩, True.intro⟩, True.intro⟩, step268398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180462 : Forces 13 101 12 [1,4,0,0,0,7,11,2,8,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4cd2c418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step180463 : Forces 13 101 12 [1,4,0,0,0,7,0,2,8,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112828 : Forces 13 101 11 [1,4,0,0,0,7,0,2,8,0,6,3] [] Required := by
  refine splitGap ?_ step180458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180459⟩, step180460⟩, step180461⟩, True.intro⟩, step180462⟩, True.intro⟩, True.intro⟩, step180463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60253 : Forces 13 101 10 [1,4,0,0,0,7,0,2,8,0,6,3] [] Required := by
  refine advance 7 9 ?_ step112828
  decide +kernel

theorem step28092 : Forces 13 101 9 [1,4,0,0,0,7,0,2,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60253
  decide +kernel

theorem step112829 : Forces 13 101 11 [1,4,0,0,0,7,0,2,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112830 : Forces 13 101 11 [1,4,10,0,0,7,0,2,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step180464 : Forces 13 101 12 [1,4,0,10,0,7,0,2,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180465 : Forces 13 101 12 [1,4,11,10,0,7,0,2,0,8,6,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step268399 : Forces 13 101 13 [1,4,0,10,11,7,0,2,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268400 : Forces 13 101 13 [1,4,12,10,11,7,0,2,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step268401 : Forces 13 101 13 [1,4,0,10,11,7,12,2,0,8,6,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268402 : Forces 13 101 13 [1,4,0,10,11,7,0,2,12,8,6,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180466 : Forces 13 101 12 [1,4,0,10,11,7,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step268399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268401⟩, True.intro⟩, step268402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268403 : Forces 13 101 13 [1,4,0,10,0,7,11,2,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268404 : Forces 13 101 13 [1,4,12,10,0,7,11,2,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step433932 : Forces 13 101 16 [1,4,0,10,12,7,11,2,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433933 : Forces 13 101 16 [1,4,15,10,12,7,11,2,0,8,6,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step433934 : Forces 13 101 16 [1,4,0,10,12,7,11,2,15,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408324 : Forces 13 101 15 [1,4,0,10,12,7,11,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step433932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357910 : Forces 13 101 14 [1,4,0,10,12,7,11,2,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step408324
  decide +kernel

theorem step268405 : Forces 13 101 13 [1,4,0,10,12,7,11,2,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step357910
  decide +kernel

theorem step268406 : Forces 13 101 13 [1,4,0,10,0,7,11,2,12,8,6,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180467 : Forces 13 101 12 [1,4,0,10,0,7,11,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step268403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268404⟩, True.intro⟩, step268405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180468 : Forces 13 101 12 [1,4,0,10,0,7,0,2,11,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112831 : Forces 13 101 11 [1,4,0,10,0,7,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step180464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180465⟩, True.intro⟩, step180466⟩, True.intro⟩, step180467⟩, True.intro⟩, step180468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112832 : Forces 13 101 11 [1,4,0,0,10,7,0,2,0,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step112833 : Forces 13 101 11 [1,4,0,0,0,7,10,2,0,8,6,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step112834 : Forces 13 101 11 [1,4,0,0,0,7,0,2,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60254 : Forces 13 101 10 [1,4,0,0,0,7,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step112829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112830⟩, step112831⟩, step112832⟩, True.intro⟩, step112833⟩, True.intro⟩, step112834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28093 : Forces 13 101 9 [1,4,0,0,0,7,0,2,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step60254
  decide +kernel

theorem step12796 : Forces 13 101 8 [1,4,0,0,0,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step28087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28088⟩, step28089⟩, step28090⟩, True.intro⟩, step28091⟩, True.intro⟩, step28092⟩, step28093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12797 : Forces 13 101 8 [1,4,0,0,0,0,7,2,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12798 : Forces 13 101 8 [1,4,0,0,0,0,0,2,7,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

end Pure13L101
