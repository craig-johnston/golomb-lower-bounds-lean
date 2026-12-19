import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28490 : Forces 14 118 11 [1,3,0,0,6,0,5,0,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52625 : Forces 14 118 12 [1,3,10,0,6,0,5,0,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step52626 : Forces 14 118 12 [1,3,10,11,6,0,5,0,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step91822 : Forces 14 118 13 [1,3,10,0,6,11,5,0,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step91823 : Forces 14 118 13 [1,3,10,12,6,11,5,0,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step91824 : Forces 14 118 13 [1,3,10,0,6,11,5,12,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step91825 : Forces 14 118 13 [1,3,10,0,6,11,5,0,12,8,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830841478c41852082902),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step91826 : Forces 14 118 13 [1,3,10,0,6,11,5,0,0,8,12,7,2] [] Required := by
  refine priced 2 [(1,p 0x1344841c2908)] ?_
  decide +kernel

theorem step52627 : Forces 14 118 12 [1,3,10,0,6,11,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step91822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91824⟩, step91825⟩, True.intro⟩, step91826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91827 : Forces 14 118 13 [1,3,10,0,6,0,5,11,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step91828 : Forces 14 118 13 [1,3,10,12,6,0,5,11,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step91829 : Forces 14 118 13 [1,3,10,0,6,12,5,11,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174269 : Forces 14 118 16 [1,3,10,0,6,0,5,11,12,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174270 : Forces 14 118 16 [1,3,10,15,6,0,5,11,12,8,0,7,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step174271 : Forces 14 118 16 [1,3,10,0,6,15,5,11,12,8,0,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174272 : Forces 14 118 16 [1,3,10,0,6,0,5,11,12,8,15,7,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step162058 : Forces 14 118 15 [1,3,10,0,6,0,5,11,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step174269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174270⟩, True.intro⟩, step174271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135414 : Forces 14 118 14 [1,3,10,0,6,0,5,11,12,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162058
  decide +kernel

theorem step91830 : Forces 14 118 13 [1,3,10,0,6,0,5,11,12,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step135414
  decide +kernel

theorem step174273 : Forces 14 118 16 [1,3,10,0,6,0,5,11,0,8,12,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step174274 : Forces 14 118 16 [1,3,10,15,6,0,5,11,0,8,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step174275 : Forces 14 118 16 [1,3,10,0,6,15,5,11,0,8,12,7,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step174276 : Forces 14 118 16 [1,3,10,0,6,0,5,11,15,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step162059 : Forces 14 118 15 [1,3,10,0,6,0,5,11,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step174273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174274⟩, True.intro⟩, step174275⟩, True.intro⟩, True.intro⟩, step174276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135415 : Forces 14 118 14 [1,3,10,0,6,0,5,11,0,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step162059
  decide +kernel

theorem step91831 : Forces 14 118 13 [1,3,10,0,6,0,5,11,0,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step135415
  decide +kernel

theorem step52628 : Forces 14 118 12 [1,3,10,0,6,0,5,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step91827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91828⟩, True.intro⟩, step91829⟩, True.intro⟩, True.intro⟩, step91830⟩, True.intro⟩, step91831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91832 : Forces 14 118 13 [1,3,10,0,6,0,5,0,11,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step91833 : Forces 14 118 13 [1,3,10,12,6,0,5,0,11,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174277 : Forces 14 118 16 [1,3,10,0,6,12,5,0,11,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174278 : Forces 14 118 16 [1,3,10,15,6,12,5,0,11,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step181109 : Forces 14 118 17 [1,3,10,0,6,12,5,15,11,8,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181110 : Forces 14 118 17 [1,3,10,16,6,12,5,15,11,8,0,7,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step181111 : Forces 14 118 17 [1,3,10,0,6,12,5,15,11,8,16,7,2] [] Required := by
  refine collision 4 7 10 12 23 ?_
  decide +kernel

theorem step174279 : Forces 14 118 16 [1,3,10,0,6,12,5,15,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step181109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174280 : Forces 14 118 16 [1,3,10,0,6,12,5,0,11,8,15,7,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step162060 : Forces 14 118 15 [1,3,10,0,6,12,5,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step174277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174279⟩, True.intro⟩, True.intro⟩, step174280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135416 : Forces 14 118 14 [1,3,10,0,6,12,5,0,11,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162060
  decide +kernel

theorem step91834 : Forces 14 118 13 [1,3,10,0,6,12,5,0,11,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step135416
  decide +kernel

theorem step174281 : Forces 14 118 16 [1,3,10,0,6,0,5,12,11,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174282 : Forces 14 118 16 [1,3,10,15,6,0,5,12,11,8,0,7,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step181112 : Forces 14 118 17 [1,3,10,0,6,15,5,12,11,8,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181113 : Forces 14 118 17 [1,3,10,16,6,15,5,12,11,8,0,7,2] [] Required := by
  refine collision 0 5 6 10 36 ?_
  decide +kernel

theorem step181114 : Forces 14 118 17 [1,3,10,0,6,15,5,12,11,8,16,7,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step174283 : Forces 14 118 16 [1,3,10,0,6,15,5,12,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step181112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174284 : Forces 14 118 16 [1,3,10,0,6,0,5,12,11,8,15,7,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step162061 : Forces 14 118 15 [1,3,10,0,6,0,5,12,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step174281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174282⟩, True.intro⟩, step174283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135417 : Forces 14 118 14 [1,3,10,0,6,0,5,12,11,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162061
  decide +kernel

theorem step91835 : Forces 14 118 13 [1,3,10,0,6,0,5,12,11,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step135417
  decide +kernel

theorem step91836 : Forces 14 118 13 [1,3,10,0,6,0,5,0,11,8,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step52629 : Forces 14 118 12 [1,3,10,0,6,0,5,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step91832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91833⟩, True.intro⟩, step91834⟩, True.intro⟩, step91835⟩, True.intro⟩, True.intro⟩, step91836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52630 : Forces 14 118 12 [1,3,10,0,6,0,5,0,0,8,11,7,2] [] Required := by
  refine priced 9999 [(312,p 0xcaa4a0e44831468a41852082902),(1,p 0xcaa4a0e44731458a41852082902),(312,p 0xbaa4a0e44731458a41852082902),(1562,p 0x2a990838f1cc5162106),(1250,p 0x264210)] ?_
  decide +kernel

theorem step28491 : Forces 14 118 11 [1,3,10,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step52625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52626⟩, True.intro⟩, step52627⟩, True.intro⟩, step52628⟩, step52629⟩, True.intro⟩, step52630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28492 : Forces 14 118 11 [1,3,0,10,6,0,5,0,0,8,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step52631 : Forces 14 118 12 [1,3,0,0,6,10,5,0,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step52632 : Forces 14 118 12 [1,3,11,0,6,10,5,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52633 : Forces 14 118 12 [1,3,0,11,6,10,5,0,0,8,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46d72907148308414420834618830c2),(769,p 0x1b356a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step52634 : Forces 14 118 12 [1,3,0,0,6,10,5,11,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step91837 : Forces 14 118 13 [1,3,0,0,6,10,5,0,11,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91838 : Forces 14 118 13 [1,3,12,0,6,10,5,0,11,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91839 : Forces 14 118 13 [1,3,0,12,6,10,5,0,11,8,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a1ab4972907148309414420834618830c2),(4,p 0xd9ab50d5a4a948389418420a34518828c2),(3,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step91840 : Forces 14 118 13 [1,3,0,0,6,10,5,12,11,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step91841 : Forces 14 118 13 [1,3,0,0,6,10,5,0,11,8,12,7,2] [] Required := by
  refine collision 4 7 10 13 21 ?_
  decide +kernel

theorem step52635 : Forces 14 118 12 [1,3,0,0,6,10,5,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step91837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91838⟩, step91839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91840⟩, True.intro⟩, True.intro⟩, step91841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52636 : Forces 14 118 12 [1,3,0,0,6,10,5,0,0,8,11,7,2] [] Required := by
  refine priced 10002 [(667,p 0xdaa520e250610828f2c518828c2),(666,p 0x553210710830d1c318818c2),(667,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step28493 : Forces 14 118 11 [1,3,0,0,6,10,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step52631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52632⟩, step52633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52634⟩, step52635⟩, True.intro⟩, step52636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52637 : Forces 14 118 12 [1,3,0,0,6,0,5,10,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step52638 : Forces 14 118 12 [1,3,11,0,6,0,5,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step52639 : Forces 14 118 12 [1,3,0,11,6,0,5,10,0,8,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x366ad46cb4a0524e4c8314418834518828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad454a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step91842 : Forces 14 118 13 [1,3,0,0,6,11,5,10,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91843 : Forces 14 118 13 [1,3,12,0,6,11,5,10,0,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step91844 : Forces 14 118 13 [1,3,0,12,6,11,5,10,0,8,0,7,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(667,p 0x366ad45ca4a04a4e24418820c2),(333,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step91845 : Forces 14 118 13 [1,3,0,0,6,11,5,10,12,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step91846 : Forces 14 118 13 [1,3,0,0,6,11,5,10,0,8,12,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step52640 : Forces 14 118 12 [1,3,0,0,6,11,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step91842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91843⟩, step91844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91845⟩, True.intro⟩, step91846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52641 : Forces 14 118 12 [1,3,0,0,6,0,5,10,11,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step91847 : Forces 14 118 13 [1,3,0,0,6,0,5,10,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step91848 : Forces 14 118 13 [1,3,12,0,6,0,5,10,0,8,11,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step91849 : Forces 14 118 13 [1,3,0,12,6,0,5,10,0,8,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step91850 : Forces 14 118 13 [1,3,0,0,6,12,5,10,0,8,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step91851 : Forces 14 118 13 [1,3,0,0,6,0,5,10,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52642 : Forces 14 118 12 [1,3,0,0,6,0,5,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step91847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91848⟩, step91849⟩, True.intro⟩, step91850⟩, True.intro⟩, True.intro⟩, step91851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28494 : Forces 14 118 11 [1,3,0,0,6,0,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step52637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52638⟩, step52639⟩, True.intro⟩, step52640⟩, True.intro⟩, True.intro⟩, step52641⟩, True.intro⟩, step52642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52643 : Forces 14 118 12 [1,3,0,0,6,0,5,0,10,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step91852 : Forces 14 118 13 [1,3,11,0,6,0,5,0,10,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step91853 : Forces 14 118 13 [1,3,11,12,6,0,5,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step91854 : Forces 14 118 13 [1,3,11,0,6,12,5,0,10,8,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step91855 : Forces 14 118 13 [1,3,11,0,6,0,5,12,10,8,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0xd9ab50d5a45ad054931478a41852082902),(256,p 0xd9ab50d5a45ad04c831478a41852082902),(257,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step91856 : Forces 14 118 13 [1,3,11,0,6,0,5,0,10,8,12,7,2] [] Required := by
  refine priced 10001 [(333,p 0x2e520e44831478a41852082902),(334,p 0x2e520e44831468a41852082902),(333,p 0x2a520e44831468a41852082902),(667,p 0x22420e3c73142108)] ?_
  decide +kernel

theorem step52644 : Forces 14 118 12 [1,3,11,0,6,0,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step91852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91853⟩, True.intro⟩, step91854⟩, True.intro⟩, step91855⟩, True.intro⟩, True.intro⟩, step91856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52645 : Forces 14 118 12 [1,3,0,11,6,0,5,0,10,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step91857 : Forces 14 118 13 [1,3,0,0,6,11,5,0,10,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91858 : Forces 14 118 13 [1,3,12,0,6,11,5,0,10,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91859 : Forces 14 118 13 [1,3,0,12,6,11,5,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step91860 : Forces 14 118 13 [1,3,0,0,6,11,5,12,10,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step91861 : Forces 14 118 13 [1,3,0,0,6,11,5,0,10,8,12,7,2] [] Required := by
  refine priced 10001 [(556,p 0x2e520e250610828f2c518828c2),(277,p 0x2a4a0e210610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step52646 : Forces 14 118 12 [1,3,0,0,6,11,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step91857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91858⟩, step91859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91860⟩, True.intro⟩, True.intro⟩, step91861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52647 : Forces 14 118 12 [1,3,0,0,6,0,5,11,10,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step52648 : Forces 14 118 12 [1,3,0,0,6,0,5,0,10,8,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step28495 : Forces 14 118 11 [1,3,0,0,6,0,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step52643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52644⟩, step52645⟩, True.intro⟩, step52646⟩, True.intro⟩, step52647⟩, True.intro⟩, True.intro⟩, step52648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28496 : Forces 14 118 11 [1,3,0,0,6,0,5,0,0,8,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step15085 : Forces 14 118 10 [1,3,0,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step28490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28491⟩, step28492⟩, True.intro⟩, step28493⟩, True.intro⟩, step28494⟩, step28495⟩, True.intro⟩, step28496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7265 : Forces 14 118 9 [1,3,0,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15085
  decide +kernel

theorem step28497 : Forces 14 118 11 [1,3,0,0,6,0,5,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28498 : Forces 14 118 11 [1,3,10,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step52649 : Forces 14 118 12 [1,3,0,10,6,0,5,0,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52650 : Forces 14 118 12 [1,3,11,10,6,0,5,0,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step52651 : Forces 14 118 12 [1,3,0,10,6,11,5,0,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step52652 : Forces 14 118 12 [1,3,0,10,6,0,5,11,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step52653 : Forces 14 118 12 [1,3,0,10,6,0,5,0,11,0,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x1b35492a520e4c831439882c518828c2),(555,p 0x1b31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step52654 : Forces 14 118 12 [1,3,0,10,6,0,5,0,0,11,8,7,2] [] Required := by
  refine priced 9 [(1,p 0xdaa520e44831441882c518828c2)] ?_
  decide +kernel

theorem step28499 : Forces 14 118 11 [1,3,0,10,6,0,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step52649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52650⟩, True.intro⟩, True.intro⟩, step52651⟩, True.intro⟩, step52652⟩, step52653⟩, step52654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28500 : Forces 14 118 11 [1,3,0,0,6,10,5,0,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28501 : Forces 14 118 11 [1,3,0,0,6,0,5,10,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step52655 : Forces 14 118 12 [1,3,0,0,6,0,5,0,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52656 : Forces 14 118 12 [1,3,11,0,6,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step52657 : Forces 14 118 12 [1,3,0,11,6,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step52658 : Forces 14 118 12 [1,3,0,0,6,11,5,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step91862 : Forces 14 118 13 [1,3,0,0,6,0,5,11,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step91863 : Forces 14 118 13 [1,3,12,0,6,0,5,11,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135418 : Forces 14 118 14 [1,3,0,12,6,0,5,11,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135419 : Forces 14 118 14 [1,3,13,12,6,0,5,11,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135420 : Forces 14 118 14 [1,3,0,12,6,13,5,11,10,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step135421 : Forces 14 118 14 [1,3,0,12,6,0,5,11,10,13,8,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step91864 : Forces 14 118 13 [1,3,0,12,6,0,5,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step135418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135419⟩, True.intro⟩, True.intro⟩, step135420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91865 : Forces 14 118 13 [1,3,0,0,6,12,5,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91866 : Forces 14 118 13 [1,3,0,0,6,0,5,11,10,12,8,7,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step52659 : Forces 14 118 12 [1,3,0,0,6,0,5,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step91862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91863⟩, step91864⟩, True.intro⟩, step91865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52660 : Forces 14 118 12 [1,3,0,0,6,0,5,0,10,11,8,7,2] [] Required := by
  refine priced 10000 [(351,p 0x5ca41c990628f2c518828c2),(175,p 0x5ca41c890628f2c518828c2),(176,p 0x54a41c890628f2c518828c2),(175,p 0x54a41c890628d2c518828c2),(702,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step28502 : Forces 14 118 11 [1,3,0,0,6,0,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step52655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52656⟩, step52657⟩, True.intro⟩, step52658⟩, True.intro⟩, step52659⟩, True.intro⟩, step52660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28503 : Forces 14 118 11 [1,3,0,0,6,0,5,0,0,10,8,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step15086 : Forces 14 118 10 [1,3,0,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step28497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28498⟩, step28499⟩, True.intro⟩, step28500⟩, True.intro⟩, step28501⟩, step28502⟩, step28503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7266 : Forces 14 118 9 [1,3,0,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15086
  decide +kernel

theorem step3165 : Forces 14 118 8 [1,3,0,0,0,6,5,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c4a0c44f34518828c2),(2,p 0x6db6d554941c420c3cd24418820c2),(2,p 0x36daa9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3166 : Forces 14 118 8 [1,3,7,0,0,6,5,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step3167 : Forces 14 118 8 [1,3,0,7,0,6,5,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(59,p 0x36db6dae520e29062239483c618830c2),(119,p 0x36db6daa4a0e25062239483c618830c2),(59,p 0x36db6daa4a0e250622394834518828c2),(946,p 0x36db6baa4a0e25061e394824418820c2),(119,p 0x36db6aaa4a0e21061e314824418820c2),(118,p 0x36daeaa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step3168 : Forces 14 118 8 [1,3,0,0,7,6,5,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x36db6db65a0e29061482913c718838c2),(80,p 0x36db6dae5a0e29061282913c718838c2),(81,p 0x36db6dae520e25061282913c618830c2),(242,p 0x1b6d7553210710830b1c318818c2),(726,p 0xdb6baa890838b1c318818c2),(242,p 0x6cb5ac4a52)] ?_
  decide +kernel

theorem step3169 : Forces 14 118 8 [1,3,0,0,0,6,5,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step7267 : Forces 14 118 9 [1,3,0,0,0,6,5,0,7,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925ca41c4a0c44f34518828c2),(2,p 0x36db6529254941c420c3cd24418820c2),(2,p 0x6db294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7268 : Forces 14 118 9 [1,3,8,0,0,6,5,0,7,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step7269 : Forces 14 118 9 [1,3,0,8,0,6,5,0,7,0,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step7270 : Forces 14 118 9 [1,3,0,0,8,6,5,0,7,0,0,0,2] [] Required := by
  refine priced 50 [(1,p 0x1b6db3549325a0e29061482913c718838c2),(1,p 0x1b6db35492e520e290612828f3c618830c2),(1,p 0x1b6db35492e520e250610828f34518828c2),(4,p 0x6db5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step7271 : Forces 14 118 9 [1,3,0,0,0,6,5,8,7,0,0,0,2] [] Required := by
  refine priced 10003 [(65,p 0x1b6db35491aa40a51c528c4d13c618830c2),(97,p 0x1b6db35491aa40a51c528c4d134618830c2),(97,p 0x1b6db35491aa40a51c528c4cf34618830c2),(65,p 0x1b6db354916a40a51c528c4cf34618830c2),(97,p 0x6db6cd524529044f34618830c2),(420,p 0x6db6cb52452903cd24418820c2),(195,p 0x6db6ca52452903cd24418820c2),(64,p 0x36db652923cd24418818c2),(292,p 0xdb652943491c318818c2),(873,p 0x6318)] ?_
  decide +kernel

theorem step7272 : Forces 14 118 9 [1,3,0,0,0,6,5,0,7,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd5a86ad25ca41c520c4cf34518828c2),(1,p 0x1b6cd5a86ad254a41c4a0c3cf2c418820c2),(1,p 0x365ad62c91c318818c2)] ?_
  decide +kernel

theorem step15087 : Forces 14 118 10 [1,3,0,0,0,6,5,0,7,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15088 : Forces 14 118 10 [1,3,9,0,0,6,5,0,7,0,8,0,2] [] Required := by
  refine priced 10000 [(263,p 0xd9ac59b35492e5a0e29062678e41862083102),(1119,p 0xd9ac5992d49264a0e21061e58841842082102),(131,p 0x6cd62cb94a49321071e2108),(592,p 0x6cc62c529421081a2108)] ?_
  decide +kernel

theorem step15089 : Forces 14 118 10 [1,3,0,9,0,6,5,0,7,0,8,0,2] [] Required := by
  refine priced 10002 [(476,p 0xd9ac59b35492a520e25062239482c518828c2),(238,p 0xd9ac59b2d492a4a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e394824418820c2),(238,p 0xd9ac5992d49264a0e25061e314824418820c2),(239,p 0xd9ac5992d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15090 : Forces 14 118 10 [1,3,0,0,9,6,5,0,7,0,8,0,2] [] Required := by
  refine priced 9998 [(135,p 0xd9ac59b3549365a0e29061482933c718838c2),(203,p 0xd9ac59b35492e520e250612828f3c618830c2),(270,p 0xd9ac59b35492e520e250610828f34518828c2),(878,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step15091 : Forces 14 118 10 [1,3,0,0,0,6,5,9,7,0,8,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step15092 : Forces 14 118 10 [1,3,0,0,0,6,5,0,7,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c4a0c44f34518828c2),(2,p 0x6cd62c6b1454941c420c3cd24418820c2),(2,p 0x1b358b26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15093 : Forces 14 118 10 [1,3,0,0,0,6,5,0,7,0,8,9,2] [] Required := by
  refine collision 5 7 11 13 11 ?_
  decide +kernel

theorem step7273 : Forces 14 118 9 [1,3,0,0,0,6,5,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step15087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15088⟩, step15089⟩, step15090⟩, True.intro⟩, True.intro⟩, step15091⟩, True.intro⟩, step15092⟩, True.intro⟩, step15093⟩, True.intro⟩
  decide +kernel

theorem step15094 : Forces 14 118 10 [1,3,0,0,0,6,5,0,7,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step15095 : Forces 14 118 10 [1,3,9,0,0,6,5,0,7,0,0,8,2] [] Required := by
  refine priced 10001 [(196,p 0x6db35492e520e29062678e41872083902),(1177,p 0x6d72949264a0e21061e58841842082102),(980,p 0x2e529421081a2108),(784,p 0x5ca5284210),(1569,p 0x2e5294),(784,p 0x5294)] ?_
  decide +kernel

theorem step15096 : Forces 14 118 10 [1,3,0,9,0,6,5,0,7,0,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step15097 : Forces 14 118 10 [1,3,0,0,9,6,5,0,7,0,0,8,2] [] Required := by
  refine priced 10002 [(444,p 0x6db35492e520e290612828f3c618830c2),(223,p 0x6db35492e520e290612828f34518828c2),(666,p 0x1b5ca524990838b1c318818c2),(667,p 0x5ad6)] ?_
  decide +kernel

theorem step15098 : Forces 14 118 10 [1,3,0,0,0,6,5,9,7,0,0,8,2] [] Required := by
  refine priced 10001 [(187,p 0x6db35491aa40c51c5a8c55344718838c2),(187,p 0x6db2d4914a40a51c528c4cd24418820c2),(654,p 0x1b6ca52452903cd24418820c2),(187,p 0x1b5ca52452903cd24418820c2),(280,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step15099 : Forces 14 118 10 [1,3,0,0,0,6,5,0,7,9,0,8,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a86ad254a41c520c44f34518828c2),(351,p 0x6cd5a86ad254a41c4a0c44f2c418820c2),(351,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(351,p 0xb5ac42103491c318818c2),(175,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step91867 : Forces 14 118 13 [1,3,0,0,0,6,5,0,7,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step91868 : Forces 14 118 13 [1,3,12,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step91869 : Forces 14 118 13 [1,3,0,12,0,6,5,0,7,0,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step135422 : Forces 14 118 14 [1,3,0,0,12,6,5,0,7,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step135423 : Forces 14 118 14 [1,3,13,0,12,6,5,0,7,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135424 : Forces 14 118 14 [1,3,0,13,12,6,5,0,7,0,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x365a924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step135425 : Forces 14 118 14 [1,3,0,0,12,6,5,13,7,0,9,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step135426 : Forces 14 118 14 [1,3,0,0,12,6,5,0,7,13,9,8,2] [] Required := by
  refine priced 9999 [(1333,p 0x13250712830f24418820c2),(667,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step91870 : Forces 14 118 13 [1,3,0,0,12,6,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step135422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135423⟩, step135424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135425⟩, True.intro⟩, step135426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91871 : Forces 14 118 13 [1,3,0,0,0,6,5,12,7,0,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91872 : Forces 14 118 13 [1,3,0,0,0,6,5,0,7,12,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52661 : Forces 14 118 12 [1,3,0,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step91867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91868⟩, step91869⟩, step91870⟩, True.intro⟩, True.intro⟩, step91871⟩, True.intro⟩, step91872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28504 : Forces 14 118 11 [1,3,0,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step52661
  decide +kernel

theorem step15100 : Forces 14 118 10 [1,3,0,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step28504
  decide +kernel

theorem step7274 : Forces 14 118 9 [1,3,0,0,0,6,5,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step15094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15095⟩, step15096⟩, step15097⟩, True.intro⟩, True.intro⟩, step15098⟩, True.intro⟩, step15099⟩, step15100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3170 : Forces 14 118 8 [1,3,0,0,0,6,5,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step7267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7268⟩, step7269⟩, step7270⟩, True.intro⟩, True.intro⟩, step7271⟩, True.intro⟩, step7272⟩, step7273⟩, step7274⟩, True.intro⟩
  decide +kernel

theorem step7275 : Forces 14 118 9 [1,3,0,0,0,6,5,0,0,7,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5ca41c4a0c44f34518828c2),(2,p 0x36d9ab51554941c420c3cd24418820c2),(2,p 0x6cd5ac9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7276 : Forces 14 118 9 [1,3,8,0,0,6,5,0,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step7277 : Forces 14 118 9 [1,3,0,8,0,6,5,0,0,7,0,0,2] [] Required := by
  refine priced 10002 [(184,p 0x1b6cd5a8dae520e29062241483c718838c2),(1043,p 0x1b6cd5a8baa4a0e25061e394824418820c2),(123,p 0x1b6cd5a8ba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step7278 : Forces 14 118 9 [1,3,0,0,8,6,5,0,0,7,0,0,2] [] Required := by
  refine priced 10007 [(74,p 0x1b6cd5a8db66a0e2d061682913c718838c2),(445,p 0x1b6cd5a8dae5a0e29061482913c718838c2),(296,p 0x6db356a2a990838b1c318818c2),(148,p 0x6db356a2a890838b1c318818c2),(296,p 0x6db2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step7279 : Forces 14 118 9 [1,3,0,0,0,6,5,8,0,7,0,0,2] [] Required := by
  refine priced 10001 [(351,p 0x1b6cd5a8b94940a49c4a4c44f2c418820c2),(351,p 0x1b6cd5a8a94940a49c4a4c44d24418820c2),(175,p 0xdb66ad454a4a04a4e44d24418820c2),(527,p 0xdb66ad454a4a04a4e3cd24418820c2),(175,p 0xdb66ad454a4a04a4e3cd24318818c2),(175,p 0x6cb5ac52523c91c318818c2)] ?_
  decide +kernel

theorem step7280 : Forces 14 118 9 [1,3,0,0,0,6,5,0,8,7,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd5a86ad25ca41c520c4cf34518828c2),(1,p 0x1b6cd5a86ad254a41c4a0c3cf2c418820c2),(1,p 0x365ad62c91c318818c2)] ?_
  decide +kernel

theorem step7281 : Forces 14 118 9 [1,3,0,0,0,6,5,0,0,7,8,0,2] [] Required := by
  refine priced 10000 [(281,p 0x1b358b1ac51b5ca41c520c44f34518828c2),(147,p 0x1b358b1ac51b5ca41c4a0c44f24418820c2),(603,p 0x1b358b1ac51754941c420c44d24418820c2),(348,p 0x1b358b1ac51744841c420c3cd24418820c2),(174,p 0x366b16318a2a42103c91c318818c2)] ?_
  decide +kernel

theorem step15101 : Forces 14 118 10 [1,3,0,0,0,6,5,0,0,7,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step15102 : Forces 14 118 10 [1,3,9,0,0,6,5,0,0,7,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x6cc5a8aa6420e21061e58841842082102),(1,p 0x5ad655121071a2108),(1,p 0x16b5952108162108),(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step15103 : Forces 14 118 10 [1,3,0,9,0,6,5,0,0,7,0,8,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8daa520e290622394834518828c2),(454,p 0x6cd5a8baa4a0e21061e394824418820c2),(455,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15104 : Forces 14 118 10 [1,3,0,0,9,6,5,0,0,7,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step15105 : Forces 14 118 10 [1,3,0,0,0,6,5,9,0,7,0,8,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step15106 : Forces 14 118 10 [1,3,0,0,0,6,5,0,9,7,0,8,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a86ad254a41c520c44f34518828c2),(351,p 0x6cd5a86ad254a41c4a0c44f2c418820c2),(351,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(351,p 0xb5ac42103491c318818c2),(175,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step15107 : Forces 14 118 10 [1,3,0,0,0,6,5,0,0,7,9,8,2] [] Required := by
  refine priced 10000 [(526,p 0x1b54a41c4a0c44f24418820c2),(316,p 0x1754941c420c3cd24418820c2),(211,p 0x1554941c420c3cd24418820c2),(105,p 0x154c841c420c3cd24418820c2),(105,p 0x1544841c420c3cd24418820c2),(105,p 0x1544841c420c3cd24318818c2),(421,p 0xaa2420e3cb24318818c2),(106,p 0xaa2420e3cb1c318818c2)] ?_
  decide +kernel

theorem step7282 : Forces 14 118 9 [1,3,0,0,0,6,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step15101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15102⟩, step15103⟩, step15104⟩, True.intro⟩, True.intro⟩, step15105⟩, step15106⟩, True.intro⟩, step15107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3171 : Forces 14 118 8 [1,3,0,0,0,6,5,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step7275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7276⟩, step7277⟩, step7278⟩, True.intro⟩, True.intro⟩, step7279⟩, step7280⟩, True.intro⟩, step7281⟩, step7282⟩, True.intro⟩
  decide +kernel

theorem step3172 : Forces 14 118 8 [1,3,0,0,0,6,5,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(81,p 0x366b166db5cb41c520c4d13c718838c2),(80,p 0x366b166db54941c4a0c44f2c418820c2),(81,p 0x366b166d74c941c4a0c44f24418820c2),(161,p 0x366b166d74c941c4a0c3cf24418820c2),(807,p 0x366b166d74c941c4a0c3cd24418820c2),(80,p 0x366b166d74c941c420c3cd24418820c2),(484,p 0x1b358b2eaa6420e3cb1c318818c2)] ?_
  decide +kernel

end Pure14L118
