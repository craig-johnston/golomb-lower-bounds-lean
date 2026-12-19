import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7387 : Forces 14 118 9 [1,3,0,0,0,0,5,0,0,6,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step7388 : Forces 14 118 9 [1,3,8,0,0,0,5,0,0,6,0,7,2] [] Required := by
  refine priced 9999 [(435,p 0xd9ab51754a41c89e68a41852082902),(869,p 0xd9ab51754941c89e58a41842082102),(870,p 0x5ad64c84207962108),(869,p 0x1321081a294a),(435,p 0x1a294a)] ?_
  decide +kernel

theorem step7389 : Forces 14 118 9 [1,3,0,8,0,0,5,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step28631 : Forces 14 118 11 [1,3,0,0,8,0,5,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52818 : Forces 14 118 12 [1,3,10,0,8,0,5,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step52819 : Forces 14 118 12 [1,3,10,11,8,0,5,0,0,6,0,7,2] [] Required := by
  refine priced 10001 [(376,p 0x6cd5a8dae520e4c83143988),(422,p 0x6cd5a8caa520e4c83143988),(94,p 0x6cd5a8ba64a0e4473143188),(235,p 0x3662d4553250722398a),(141,p 0x365ad4553210722398a),(47,p 0x6ad64d321071e318a),(93,p 0x6ad64c8420398c),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step92150 : Forces 14 118 13 [1,3,10,0,8,11,5,0,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step92151 : Forces 14 118 13 [1,3,10,12,8,11,5,0,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step92152 : Forces 14 118 13 [1,3,10,0,8,11,5,12,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174309 : Forces 14 118 16 [1,3,10,0,8,11,5,0,12,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174310 : Forces 14 118 16 [1,3,10,15,8,11,5,0,12,6,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a862d254a41c420c),(1,p 0x4210)] ?_
  decide +kernel

theorem step174311 : Forces 14 118 16 [1,3,10,0,8,11,5,15,12,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step174312 : Forces 14 118 16 [1,3,10,0,8,11,5,0,12,6,15,7,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step162222 : Forces 14 118 15 [1,3,10,0,8,11,5,0,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step174309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174311⟩, True.intro⟩, True.intro⟩, step174312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135622 : Forces 14 118 14 [1,3,10,0,8,11,5,0,12,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162222
  decide +kernel

theorem step92153 : Forces 14 118 13 [1,3,10,0,8,11,5,0,12,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step135622
  decide +kernel

theorem step92154 : Forces 14 118 13 [1,3,10,0,8,11,5,0,0,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step52820 : Forces 14 118 12 [1,3,10,0,8,11,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step92150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92152⟩, step92153⟩, True.intro⟩, step92154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92155 : Forces 14 118 13 [1,3,10,0,8,0,5,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step92156 : Forces 14 118 13 [1,3,10,12,8,0,5,11,0,6,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step174313 : Forces 14 118 16 [1,3,10,0,8,12,5,11,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174314 : Forces 14 118 16 [1,3,10,15,8,12,5,11,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step186470 : Forces 14 118 19 [1,3,10,0,8,12,5,11,15,6,0,7,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186471 : Forces 14 118 19 [1,3,10,18,8,12,5,11,15,6,0,7,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step186472 : Forces 14 118 19 [1,3,10,0,8,12,5,11,15,6,18,7,2] [] Required := by
  refine collision 4 7 10 12 25 ?_
  decide +kernel

theorem step185077 : Forces 14 118 18 [1,3,10,0,8,12,5,11,15,6,0,7,2] [] Required := by
  refine splitGap ?_ step186470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181131 : Forces 14 118 17 [1,3,10,0,8,12,5,11,15,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step185077
  decide +kernel

theorem step174315 : Forces 14 118 16 [1,3,10,0,8,12,5,11,15,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step181131
  decide +kernel

theorem step174316 : Forces 14 118 16 [1,3,10,0,8,12,5,11,0,6,15,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step162223 : Forces 14 118 15 [1,3,10,0,8,12,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step174313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174315⟩, True.intro⟩, step174316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135623 : Forces 14 118 14 [1,3,10,0,8,12,5,11,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162223
  decide +kernel

theorem step92157 : Forces 14 118 13 [1,3,10,0,8,12,5,11,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step135623
  decide +kernel

theorem step92158 : Forces 14 118 13 [1,3,10,0,8,0,5,11,12,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step92159 : Forces 14 118 13 [1,3,10,0,8,0,5,11,0,6,12,7,2] [] Required := by
  refine priced 10001 [(833,p 0x6ca4a0524e44831468a41852082902),(834,p 0xa9294111cc5162106)] ?_
  decide +kernel

theorem step52821 : Forces 14 118 12 [1,3,10,0,8,0,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step92155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92156⟩, True.intro⟩, step92157⟩, True.intro⟩, True.intro⟩, step92158⟩, True.intro⟩, step92159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92160 : Forces 14 118 13 [1,3,10,0,8,0,5,0,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92161 : Forces 14 118 13 [1,3,10,12,8,0,5,0,11,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step92162 : Forces 14 118 13 [1,3,10,0,8,12,5,0,11,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step92163 : Forces 14 118 13 [1,3,10,0,8,0,5,12,11,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92164 : Forces 14 118 13 [1,3,10,0,8,0,5,0,11,6,12,7,2] [] Required := by
  refine priced 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step52822 : Forces 14 118 12 [1,3,10,0,8,0,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step92160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92161⟩, True.intro⟩, step92162⟩, True.intro⟩, step92163⟩, True.intro⟩, True.intro⟩, step92164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52823 : Forces 14 118 12 [1,3,10,0,8,0,5,0,0,6,11,7,2] [] Required := by
  refine priced 9999 [(312,p 0xcaa4a0e44831468a41852082902),(1,p 0xcaa4a0e44731458a41852082902),(312,p 0xbaa4a0e44731458a41852082902),(1562,p 0x2a990838f1cc5162106),(1250,p 0x264210)] ?_
  decide +kernel

theorem step28632 : Forces 14 118 11 [1,3,10,0,8,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step52818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52819⟩, True.intro⟩, step52820⟩, True.intro⟩, step52821⟩, step52822⟩, True.intro⟩, step52823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28633 : Forces 14 118 11 [1,3,0,10,8,0,5,0,0,6,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step52824 : Forces 14 118 12 [1,3,0,0,8,10,5,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step52825 : Forces 14 118 12 [1,3,11,0,8,10,5,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52826 : Forces 14 118 12 [1,3,0,11,8,10,5,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46d72907128308414420834518828c2),(271,p 0x366ad46d5290712830841442082c518828c2),(270,p 0x1b356a36a948389418420a2c518828c2),(270,p 0x1b356a2ea928388418420a2c518828c2)] ?_
  decide +kernel

theorem step92165 : Forces 14 118 13 [1,3,0,0,8,10,5,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92166 : Forces 14 118 13 [1,3,12,0,8,10,5,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92167 : Forces 14 118 13 [1,3,0,12,8,10,5,11,0,6,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step92168 : Forces 14 118 13 [1,3,0,0,8,10,5,11,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step92169 : Forces 14 118 13 [1,3,0,0,8,10,5,11,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step52827 : Forces 14 118 12 [1,3,0,0,8,10,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step92165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92166⟩, step92167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92168⟩, True.intro⟩, step92169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92170 : Forces 14 118 13 [1,3,0,0,8,10,5,0,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92171 : Forces 14 118 13 [1,3,12,0,8,10,5,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92172 : Forces 14 118 13 [1,3,0,12,8,10,5,0,11,6,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a1ab4972907148309414420834618830c2),(4,p 0xd9ab50d5a4a948389418420a34518828c2),(3,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step92173 : Forces 14 118 13 [1,3,0,0,8,10,5,12,11,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92174 : Forces 14 118 13 [1,3,0,0,8,10,5,0,11,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step52828 : Forces 14 118 12 [1,3,0,0,8,10,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step92170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92171⟩, step92172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92173⟩, True.intro⟩, True.intro⟩, step92174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52829 : Forces 14 118 12 [1,3,0,0,8,10,5,0,0,6,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step28634 : Forces 14 118 11 [1,3,0,0,8,10,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step52824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52825⟩, step52826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52827⟩, step52828⟩, True.intro⟩, step52829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52830 : Forces 14 118 12 [1,3,0,0,8,0,5,10,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step52831 : Forces 14 118 12 [1,3,11,0,8,0,5,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step52832 : Forces 14 118 12 [1,3,0,11,8,0,5,10,0,6,0,7,2] [] Required := by
  refine priced 10001 [(469,p 0x366ad46cb4a0524e44831439882c518828c2),(156,p 0x366ad45ca4a0524e44831439882c518828c2),(469,p 0x366ad45ca4a0524e44831439882c418820c2),(156,p 0x366ad454a4a0524e44831439882c418820c2)] ?_
  decide +kernel

theorem step92175 : Forces 14 118 13 [1,3,0,0,8,11,5,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92176 : Forces 14 118 13 [1,3,12,0,8,11,5,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92177 : Forces 14 118 13 [1,3,0,12,8,11,5,10,0,6,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step92178 : Forces 14 118 13 [1,3,0,0,8,11,5,10,12,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step92179 : Forces 14 118 13 [1,3,0,0,8,11,5,10,0,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step52833 : Forces 14 118 12 [1,3,0,0,8,11,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step92175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92176⟩, step92177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92178⟩, True.intro⟩, step92179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52834 : Forces 14 118 12 [1,3,0,0,8,0,5,10,11,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step52835 : Forces 14 118 12 [1,3,0,0,8,0,5,10,0,6,11,7,2] [] Required := by
  refine priced 13 [(1,p 0xd96940a49c890628f2c518828c2),(1,p 0x5494a088e628b24318818c2)] ?_
  decide +kernel

theorem step28635 : Forces 14 118 11 [1,3,0,0,8,0,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step52830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52831⟩, step52832⟩, True.intro⟩, step52833⟩, True.intro⟩, True.intro⟩, step52834⟩, True.intro⟩, step52835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52836 : Forces 14 118 12 [1,3,0,0,8,0,5,0,10,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92180 : Forces 14 118 13 [1,3,11,0,8,0,5,0,10,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92181 : Forces 14 118 13 [1,3,11,12,8,0,5,0,10,6,0,7,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd5a86ad25ca41ca9062873103186),(550,p 0x6cd5a86ad25ca41c99062873103186),(31,p 0x366ad435692a520e4c83143188),(168,p 0x366ad431692a4a0e4473143188),(321,p 0x1b356a2a4a0e4473143188),(107,p 0xd9ab515210722398a),(31,p 0x8420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step135624 : Forces 14 118 14 [1,3,11,0,8,12,5,0,10,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step135625 : Forces 14 118 14 [1,3,11,13,8,12,5,0,10,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step135626 : Forces 14 118 14 [1,3,11,0,8,12,5,13,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step135627 : Forces 14 118 14 [1,3,11,0,8,12,5,0,10,6,13,7,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step92182 : Forces 14 118 13 [1,3,11,0,8,12,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step135624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135626⟩, True.intro⟩, True.intro⟩, step135627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92183 : Forces 14 118 13 [1,3,11,0,8,0,5,12,10,6,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0xd9ab50d5a45ad054931478a41852082902),(256,p 0xd9ab50d5a45ad04c831478a41852082902),(257,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step92184 : Forces 14 118 13 [1,3,11,0,8,0,5,0,10,6,12,7,2] [] Required := by
  refine priced 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step52837 : Forces 14 118 12 [1,3,11,0,8,0,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step92180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92181⟩, True.intro⟩, step92182⟩, True.intro⟩, step92183⟩, True.intro⟩, True.intro⟩, step92184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52838 : Forces 14 118 12 [1,3,0,11,8,0,5,0,10,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step52839 : Forces 14 118 12 [1,3,0,0,8,11,5,0,10,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step52840 : Forces 14 118 12 [1,3,0,0,8,0,5,11,10,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step52841 : Forces 14 118 12 [1,3,0,0,8,0,5,0,10,6,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28636 : Forces 14 118 11 [1,3,0,0,8,0,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step52836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52837⟩, step52838⟩, True.intro⟩, step52839⟩, True.intro⟩, step52840⟩, True.intro⟩, True.intro⟩, step52841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28637 : Forces 14 118 11 [1,3,0,0,8,0,5,0,0,6,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step15251 : Forces 14 118 10 [1,3,0,0,8,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step28631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28632⟩, step28633⟩, True.intro⟩, step28634⟩, True.intro⟩, step28635⟩, step28636⟩, True.intro⟩, step28637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7390 : Forces 14 118 9 [1,3,0,0,8,0,5,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15251
  decide +kernel

theorem step28638 : Forces 14 118 11 [1,3,0,0,0,8,5,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28639 : Forces 14 118 11 [1,3,10,0,0,8,5,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step52842 : Forces 14 118 12 [1,3,0,10,0,8,5,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92185 : Forces 14 118 13 [1,3,11,10,0,8,5,0,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step92186 : Forces 14 118 13 [1,3,11,10,12,8,5,0,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step92187 : Forces 14 118 13 [1,3,11,10,0,8,5,12,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step92188 : Forces 14 118 13 [1,3,11,10,0,8,5,0,12,6,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a1ab49529071483111ca40c51852882942),(1,p 0x366ad42d692a4a0e21061e3148)] ?_
  decide +kernel

theorem step92189 : Forces 14 118 13 [1,3,11,10,0,8,5,0,0,6,12,7,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step52843 : Forces 14 118 12 [1,3,11,10,0,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step92185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92186⟩, True.intro⟩, True.intro⟩, step92187⟩, step92188⟩, True.intro⟩, step92189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52844 : Forces 14 118 12 [1,3,0,10,11,8,5,0,0,6,0,7,2] [] Required := by
  refine priced 10002 [(417,p 0x366ad46d72907148308414420834618830c2),(833,p 0xd9ab51754941c420c24418820c2)] ?_
  decide +kernel

theorem step52845 : Forces 14 118 12 [1,3,0,10,0,8,5,11,0,6,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52846 : Forces 14 118 12 [1,3,0,10,0,8,5,0,11,6,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad435692a520e29062239482c518828c2),(577,p 0x366ad435692a520e25061e39482c518828c2),(192,p 0x366ad42d692a520e25061e314824418820c2)] ?_
  decide +kernel

theorem step52847 : Forces 14 118 12 [1,3,0,10,0,8,5,0,0,6,11,7,2] [] Required := by
  refine priced 10002 [(333,p 0xdaa4a0e250622394824418820c2),(334,p 0xbaa4a0e250622394824418820c2),(333,p 0xbaa4a0e21061e394824418820c2),(667,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step28640 : Forces 14 118 11 [1,3,0,10,0,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step52842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52843⟩, True.intro⟩, step52844⟩, True.intro⟩, True.intro⟩, step52845⟩, step52846⟩, True.intro⟩, step52847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52848 : Forces 14 118 12 [1,3,0,0,10,8,5,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step92190 : Forces 14 118 13 [1,3,11,0,10,8,5,0,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step92191 : Forces 14 118 13 [1,3,11,12,10,8,5,0,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step92192 : Forces 14 118 13 [1,3,11,0,10,8,5,12,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step92193 : Forces 14 118 13 [1,3,11,0,10,8,5,0,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step92194 : Forces 14 118 13 [1,3,11,0,10,8,5,0,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step52849 : Forces 14 118 12 [1,3,11,0,10,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step92190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92192⟩, step92193⟩, True.intro⟩, step92194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52850 : Forces 14 118 12 [1,3,0,11,10,8,5,0,0,6,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step92195 : Forces 14 118 13 [1,3,0,0,10,8,5,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92196 : Forces 14 118 13 [1,3,12,0,10,8,5,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92197 : Forces 14 118 13 [1,3,0,12,10,8,5,11,0,6,0,7,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd5a8b94940a49c4a4c2c518828c2),(392,p 0x6cd5a8b94940a49c4a4c24418820c2),(196,p 0x6cd5a8a94940a49c4a4c24418820c2),(785,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step92198 : Forces 14 118 13 [1,3,0,0,10,8,5,11,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step92199 : Forces 14 118 13 [1,3,0,0,10,8,5,11,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step52851 : Forces 14 118 12 [1,3,0,0,10,8,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step92195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92196⟩, step92197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92198⟩, True.intro⟩, step92199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92200 : Forces 14 118 13 [1,3,0,0,10,8,5,0,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92201 : Forces 14 118 13 [1,3,12,0,10,8,5,0,11,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step92202 : Forces 14 118 13 [1,3,0,12,10,8,5,0,11,6,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0xd9ab50d5a4b94838a418420a34618830c2),(384,p 0xd9ab50d5a4b94838a418420a34518828c2),(257,p 0x6cd5a86ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step92203 : Forces 14 118 13 [1,3,0,0,10,8,5,12,11,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92204 : Forces 14 118 13 [1,3,0,0,10,8,5,0,11,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step52852 : Forces 14 118 12 [1,3,0,0,10,8,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step92200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92201⟩, step92202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92203⟩, True.intro⟩, True.intro⟩, step92204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52853 : Forces 14 118 12 [1,3,0,0,10,8,5,0,0,6,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step28641 : Forces 14 118 11 [1,3,0,0,10,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step52848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52849⟩, step52850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52851⟩, step52852⟩, True.intro⟩, step52853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28642 : Forces 14 118 11 [1,3,0,0,0,8,5,10,0,6,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step52854 : Forces 14 118 12 [1,3,0,0,0,8,5,0,10,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step52855 : Forces 14 118 12 [1,3,11,0,0,8,5,0,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step52856 : Forces 14 118 12 [1,3,0,11,0,8,5,0,10,6,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad435692a520e29062239482c518828c2),(577,p 0x366ad435692a520e25061e39482c518828c2),(192,p 0x366ad42d692a520e25061e314824418820c2)] ?_
  decide +kernel

theorem step92205 : Forces 14 118 13 [1,3,0,0,11,8,5,0,10,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92206 : Forces 14 118 13 [1,3,12,0,11,8,5,0,10,6,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step92207 : Forces 14 118 13 [1,3,0,12,11,8,5,0,10,6,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0xd9ab50d5a4b94838a418420a34618830c2),(384,p 0xd9ab50d5a4b94838a418420a34518828c2),(257,p 0x6cd5a86ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step92208 : Forces 14 118 13 [1,3,0,0,11,8,5,12,10,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step92209 : Forces 14 118 13 [1,3,0,0,11,8,5,0,10,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step52857 : Forces 14 118 12 [1,3,0,0,11,8,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step92205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92206⟩, step92207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92208⟩, True.intro⟩, True.intro⟩, step92209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52858 : Forces 14 118 12 [1,3,0,0,0,8,5,11,10,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step52859 : Forces 14 118 12 [1,3,0,0,0,8,5,0,10,6,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step28643 : Forces 14 118 11 [1,3,0,0,0,8,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step52854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52855⟩, step52856⟩, step52857⟩, True.intro⟩, True.intro⟩, step52858⟩, True.intro⟩, True.intro⟩, step52859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28644 : Forces 14 118 11 [1,3,0,0,0,8,5,0,0,6,10,7,2] [] Required := by
  refine priced 10001 [(244,p 0x1b5ca41c520c44f24418820c2),(244,p 0x1754941c420c3cd24418820c2),(894,p 0x174c841c420c3cd24418820c2),(244,p 0x174c841c420c3cd1c318818c2),(81,p 0x154c841c420c3cd1c318818c2),(244,p 0x154c841c420c3cb1c318818c2),(82,p 0x4a52)] ?_
  decide +kernel

theorem step15252 : Forces 14 118 10 [1,3,0,0,0,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step28638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28639⟩, step28640⟩, step28641⟩, True.intro⟩, True.intro⟩, step28642⟩, step28643⟩, True.intro⟩, step28644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7391 : Forces 14 118 9 [1,3,0,0,0,8,5,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15252
  decide +kernel

theorem step7392 : Forces 14 118 9 [1,3,0,0,0,0,5,8,0,6,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step7393 : Forces 14 118 9 [1,3,0,0,0,0,5,0,8,6,0,7,2] [] Required := by
  refine priced 9997 [(345,p 0xd9ab50d5a4b94839544f2c518828c2),(517,p 0xd9ab50d5a4a94839344f2c518828c2),(172,p 0xd9ab50d5a4a9483933cd2c418820c2),(173,p 0x2d6b10840f2c91c318818c2),(172,p 0x2d6b1e294a1c318818c2)] ?_
  decide +kernel

theorem step7394 : Forces 14 118 9 [1,3,0,0,0,0,5,0,0,6,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step3200 : Forces 14 118 8 [1,3,0,0,0,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step7387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7388⟩, step7389⟩, step7390⟩, step7391⟩, True.intro⟩, step7392⟩, step7393⟩, True.intro⟩, step7394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3201 : Forces 14 118 8 [1,3,0,0,0,0,5,0,0,0,6,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6b94839344f34518828c2),(2,p 0x6cd62cdaaa9283913cd24418820c2),(2,p 0x6cd62caa6990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3202 : Forces 14 118 8 [1,3,7,0,0,0,5,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(424,p 0x366b166db5ca41c9a278c41852082902),(593,p 0x366b166d74c941c89e58a41842082102),(254,p 0x366b165d54c941c89e58841842082102),(509,p 0x366b165d34c841c79a2108)] ?_
  decide +kernel

end Pure14L118
