import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31805 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58764 : Forces 14 118 12 [1,3,10,0,6,0,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step58765 : Forces 14 118 12 [1,3,10,11,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step100794 : Forces 14 118 13 [1,3,10,0,6,11,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step100795 : Forces 14 118 13 [1,3,10,12,6,11,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step176001 : Forces 14 118 16 [1,3,10,0,6,11,8,12,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176002 : Forces 14 118 16 [1,3,10,15,6,11,8,12,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step182156 : Forces 14 118 17 [1,3,10,0,6,11,8,12,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182157 : Forces 14 118 17 [1,3,10,16,6,11,8,12,15,9,0,5,2] [] Required := by
  refine collision 0 5 7 10 36 ?_
  decide +kernel

theorem step182158 : Forces 14 118 17 [1,3,10,0,6,11,8,12,15,9,16,5,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step176003 : Forces 14 118 16 [1,3,10,0,6,11,8,12,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step182156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176004 : Forces 14 118 16 [1,3,10,0,6,11,8,12,0,9,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165570 : Forces 14 118 15 [1,3,10,0,6,11,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176003⟩, True.intro⟩, step176004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141330 : Forces 14 118 14 [1,3,10,0,6,11,8,12,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165570
  decide +kernel

theorem step100796 : Forces 14 118 13 [1,3,10,0,6,11,8,12,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141330
  decide +kernel

theorem step176005 : Forces 14 118 16 [1,3,10,0,6,11,8,0,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176006 : Forces 14 118 16 [1,3,10,15,6,11,8,0,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step182159 : Forces 14 118 17 [1,3,10,0,6,11,8,15,12,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182160 : Forces 14 118 17 [1,3,10,16,6,11,8,15,12,9,0,5,2] [] Required := by
  refine collision 0 5 7 10 36 ?_
  decide +kernel

theorem step182161 : Forces 14 118 17 [1,3,10,0,6,11,8,15,12,9,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176007 : Forces 14 118 16 [1,3,10,0,6,11,8,15,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step182159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182162 : Forces 14 118 17 [1,3,10,0,6,11,8,0,12,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182163 : Forces 14 118 17 [1,3,10,16,6,11,8,0,12,9,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182164 : Forces 14 118 17 [1,3,10,0,6,11,8,16,12,9,15,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step176008 : Forces 14 118 16 [1,3,10,0,6,11,8,0,12,9,15,5,2] [] Required := by
  refine splitGap ?_ step182162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165571 : Forces 14 118 15 [1,3,10,0,6,11,8,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176007⟩, True.intro⟩, True.intro⟩, step176008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141331 : Forces 14 118 14 [1,3,10,0,6,11,8,0,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165571
  decide +kernel

theorem step100797 : Forces 14 118 13 [1,3,10,0,6,11,8,0,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141331
  decide +kernel

theorem step100798 : Forces 14 118 13 [1,3,10,0,6,11,8,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58766 : Forces 14 118 12 [1,3,10,0,6,11,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100796⟩, step100797⟩, True.intro⟩, step100798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100799 : Forces 14 118 13 [1,3,10,0,6,0,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step100800 : Forces 14 118 13 [1,3,10,12,6,0,8,11,0,9,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step176009 : Forces 14 118 16 [1,3,10,0,6,12,8,11,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176010 : Forces 14 118 16 [1,3,10,15,6,12,8,11,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step176011 : Forces 14 118 16 [1,3,10,0,6,12,8,11,15,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step176012 : Forces 14 118 16 [1,3,10,0,6,12,8,11,0,9,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step165572 : Forces 14 118 15 [1,3,10,0,6,12,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176011⟩, True.intro⟩, step176012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141332 : Forces 14 118 14 [1,3,10,0,6,12,8,11,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165572
  decide +kernel

theorem step100801 : Forces 14 118 13 [1,3,10,0,6,12,8,11,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141332
  decide +kernel

theorem step176013 : Forces 14 118 16 [1,3,10,0,6,0,8,11,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176014 : Forces 14 118 16 [1,3,10,15,6,0,8,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step176015 : Forces 14 118 16 [1,3,10,0,6,15,8,11,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176016 : Forces 14 118 16 [1,3,10,0,6,0,8,11,12,9,15,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step165573 : Forces 14 118 15 [1,3,10,0,6,0,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176014⟩, True.intro⟩, step176015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141333 : Forces 14 118 14 [1,3,10,0,6,0,8,11,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165573
  decide +kernel

theorem step100802 : Forces 14 118 13 [1,3,10,0,6,0,8,11,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141333
  decide +kernel

theorem step100803 : Forces 14 118 13 [1,3,10,0,6,0,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58767 : Forces 14 118 12 [1,3,10,0,6,0,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100800⟩, True.intro⟩, step100801⟩, True.intro⟩, True.intro⟩, step100802⟩, True.intro⟩, step100803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100804 : Forces 14 118 13 [1,3,10,0,6,0,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step100805 : Forces 14 118 13 [1,3,10,12,6,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step100806 : Forces 14 118 13 [1,3,10,0,6,12,8,0,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100807 : Forces 14 118 13 [1,3,10,0,6,0,8,12,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step100808 : Forces 14 118 13 [1,3,10,0,6,0,8,0,11,9,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step58768 : Forces 14 118 12 [1,3,10,0,6,0,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step100804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100805⟩, True.intro⟩, step100806⟩, True.intro⟩, step100807⟩, True.intro⟩, True.intro⟩, step100808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58769 : Forces 14 118 12 [1,3,10,0,6,0,8,0,0,9,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step31806 : Forces 14 118 11 [1,3,10,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58765⟩, True.intro⟩, step58766⟩, True.intro⟩, step58767⟩, step58768⟩, True.intro⟩, step58769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58770 : Forces 14 118 12 [1,3,0,10,6,0,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58771 : Forces 14 118 12 [1,3,11,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step100809 : Forces 14 118 13 [1,3,0,10,6,11,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step100810 : Forces 14 118 13 [1,3,12,10,6,11,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step141334 : Forces 14 118 14 [1,3,0,10,6,11,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141335 : Forces 14 118 14 [1,3,13,10,6,11,8,12,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141336 : Forces 14 118 14 [1,3,0,10,6,11,8,12,13,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step141337 : Forces 14 118 14 [1,3,0,10,6,11,8,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100811 : Forces 14 118 13 [1,3,0,10,6,11,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141336⟩, True.intro⟩, step141337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100812 : Forces 14 118 13 [1,3,0,10,6,11,8,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step100813 : Forces 14 118 13 [1,3,0,10,6,11,8,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58772 : Forces 14 118 12 [1,3,0,10,6,11,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100811⟩, step100812⟩, True.intro⟩, step100813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100814 : Forces 14 118 13 [1,3,0,10,6,0,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100815 : Forces 14 118 13 [1,3,12,10,6,0,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141338 : Forces 14 118 14 [1,3,0,10,6,12,8,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141339 : Forces 14 118 14 [1,3,13,10,6,12,8,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step141340 : Forces 14 118 14 [1,3,0,10,6,12,8,11,13,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141341 : Forces 14 118 14 [1,3,0,10,6,12,8,11,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100816 : Forces 14 118 13 [1,3,0,10,6,12,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141340⟩, True.intro⟩, step141341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100817 : Forces 14 118 13 [1,3,0,10,6,0,8,11,12,9,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100818 : Forces 14 118 13 [1,3,0,10,6,0,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58773 : Forces 14 118 12 [1,3,0,10,6,0,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100815⟩, True.intro⟩, True.intro⟩, step100816⟩, True.intro⟩, True.intro⟩, step100817⟩, True.intro⟩, step100818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58774 : Forces 14 118 12 [1,3,0,10,6,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step58775 : Forces 14 118 12 [1,3,0,10,6,0,8,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31807 : Forces 14 118 11 [1,3,0,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58771⟩, True.intro⟩, True.intro⟩, step58772⟩, True.intro⟩, step58773⟩, step58774⟩, True.intro⟩, step58775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58776 : Forces 14 118 12 [1,3,0,0,6,10,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step100819 : Forces 14 118 13 [1,3,11,0,6,10,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step100820 : Forces 14 118 13 [1,3,11,12,6,10,8,0,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141342 : Forces 14 118 14 [1,3,11,0,6,10,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141343 : Forces 14 118 14 [1,3,11,13,6,10,8,12,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step185452 : Forces 14 118 18 [1,3,11,0,6,10,8,12,13,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185453 : Forces 14 118 18 [1,3,11,17,6,10,8,12,13,9,0,5,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step185454 : Forces 14 118 18 [1,3,11,0,6,10,8,12,13,9,17,5,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step182165 : Forces 14 118 17 [1,3,11,0,6,10,8,12,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step185452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176017 : Forces 14 118 16 [1,3,11,0,6,10,8,12,13,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step182165
  decide +kernel

theorem step165574 : Forces 14 118 15 [1,3,11,0,6,10,8,12,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176017
  decide +kernel

theorem step141344 : Forces 14 118 14 [1,3,11,0,6,10,8,12,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165574
  decide +kernel

theorem step141345 : Forces 14 118 14 [1,3,11,0,6,10,8,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100821 : Forces 14 118 13 [1,3,11,0,6,10,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141344⟩, True.intro⟩, step141345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141346 : Forces 14 118 14 [1,3,11,0,6,10,8,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141347 : Forces 14 118 14 [1,3,11,13,6,10,8,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step141348 : Forces 14 118 14 [1,3,11,0,6,10,8,13,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141349 : Forces 14 118 14 [1,3,11,0,6,10,8,0,12,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100822 : Forces 14 118 13 [1,3,11,0,6,10,8,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141348⟩, True.intro⟩, True.intro⟩, step141349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100823 : Forces 14 118 13 [1,3,11,0,6,10,8,0,0,9,12,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x5532107162106),(1428,p 0x5512107162106),(1429,p 0x1344841c2108)] ?_
  decide +kernel

theorem step58777 : Forces 14 118 12 [1,3,11,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100821⟩, step100822⟩, True.intro⟩, step100823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100824 : Forces 14 118 13 [1,3,0,11,6,10,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step100825 : Forces 14 118 13 [1,3,12,11,6,10,8,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141350 : Forces 14 118 14 [1,3,0,11,6,10,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141351 : Forces 14 118 14 [1,3,13,11,6,10,8,12,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step141352 : Forces 14 118 14 [1,3,0,11,6,10,8,12,13,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141353 : Forces 14 118 14 [1,3,0,11,6,10,8,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100826 : Forces 14 118 13 [1,3,0,11,6,10,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141352⟩, True.intro⟩, step141353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100827 : Forces 14 118 13 [1,3,0,11,6,10,8,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step100828 : Forces 14 118 13 [1,3,0,11,6,10,8,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58778 : Forces 14 118 12 [1,3,0,11,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100826⟩, step100827⟩, True.intro⟩, step100828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100829 : Forces 14 118 13 [1,3,0,0,6,10,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step100830 : Forces 14 118 13 [1,3,12,0,6,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100831 : Forces 14 118 13 [1,3,0,12,6,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141354 : Forces 14 118 14 [1,3,0,0,6,10,8,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141355 : Forces 14 118 14 [1,3,13,0,6,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step141356 : Forces 14 118 14 [1,3,0,13,6,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141357 : Forces 14 118 14 [1,3,0,0,6,10,8,11,12,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100832 : Forces 14 118 13 [1,3,0,0,6,10,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141355⟩, step141356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100833 : Forces 14 118 13 [1,3,0,0,6,10,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58779 : Forces 14 118 12 [1,3,0,0,6,10,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100830⟩, step100831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100832⟩, True.intro⟩, step100833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100834 : Forces 14 118 13 [1,3,0,0,6,10,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step100835 : Forces 14 118 13 [1,3,12,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100836 : Forces 14 118 13 [1,3,0,12,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step100837 : Forces 14 118 13 [1,3,0,0,6,10,8,12,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step141358 : Forces 14 118 14 [1,3,0,0,6,10,8,0,11,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step141359 : Forces 14 118 14 [1,3,13,0,6,10,8,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141360 : Forces 14 118 14 [1,3,0,13,6,10,8,0,11,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141361 : Forces 14 118 14 [1,3,0,0,6,10,8,13,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step100838 : Forces 14 118 13 [1,3,0,0,6,10,8,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step141358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141359⟩, step141360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58780 : Forces 14 118 12 [1,3,0,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step100834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100835⟩, step100836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100837⟩, True.intro⟩, True.intro⟩, step100838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58781 : Forces 14 118 12 [1,3,0,0,6,10,8,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31808 : Forces 14 118 11 [1,3,0,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58777⟩, step58778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58779⟩, step58780⟩, True.intro⟩, step58781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58782 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step100839 : Forces 14 118 13 [1,3,11,0,6,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step100840 : Forces 14 118 13 [1,3,11,12,6,0,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step100841 : Forces 14 118 13 [1,3,11,0,6,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141362 : Forces 14 118 14 [1,3,11,0,6,0,8,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141363 : Forces 14 118 14 [1,3,11,13,6,0,8,10,12,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step141364 : Forces 14 118 14 [1,3,11,0,6,13,8,10,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141365 : Forces 14 118 14 [1,3,11,0,6,0,8,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step100842 : Forces 14 118 13 [1,3,11,0,6,0,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141363⟩, True.intro⟩, step141364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141366 : Forces 14 118 14 [1,3,11,0,6,0,8,10,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step141367 : Forces 14 118 14 [1,3,11,13,6,0,8,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141368 : Forces 14 118 14 [1,3,11,0,6,13,8,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step141369 : Forces 14 118 14 [1,3,11,0,6,0,8,10,13,9,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x44831468a41852082902),(1,p 0x3c63142108)] ?_
  decide +kernel

theorem step100843 : Forces 14 118 13 [1,3,11,0,6,0,8,10,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step141366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141367⟩, True.intro⟩, step141368⟩, True.intro⟩, True.intro⟩, step141369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58783 : Forces 14 118 12 [1,3,11,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100840⟩, True.intro⟩, step100841⟩, True.intro⟩, True.intro⟩, step100842⟩, True.intro⟩, step100843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100844 : Forces 14 118 13 [1,3,0,11,6,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100845 : Forces 14 118 13 [1,3,12,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step100846 : Forces 14 118 13 [1,3,0,11,6,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step100847 : Forces 14 118 13 [1,3,0,11,6,0,8,10,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step100848 : Forces 14 118 13 [1,3,0,11,6,0,8,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58784 : Forces 14 118 12 [1,3,0,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100845⟩, True.intro⟩, True.intro⟩, step100846⟩, True.intro⟩, True.intro⟩, step100847⟩, True.intro⟩, step100848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100849 : Forces 14 118 13 [1,3,0,0,6,11,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141370 : Forces 14 118 14 [1,3,12,0,6,11,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141371 : Forces 14 118 14 [1,3,12,13,6,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step165575 : Forces 14 118 15 [1,3,12,0,6,11,8,10,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165576 : Forces 14 118 15 [1,3,12,14,6,11,8,10,13,9,0,5,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step165577 : Forces 14 118 15 [1,3,12,0,6,11,8,10,13,9,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step141372 : Forces 14 118 14 [1,3,12,0,6,11,8,10,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step165575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141373 : Forces 14 118 14 [1,3,12,0,6,11,8,10,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step100850 : Forces 14 118 13 [1,3,12,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141372⟩, True.intro⟩, step141373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100851 : Forces 14 118 13 [1,3,0,12,6,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step141374 : Forces 14 118 14 [1,3,0,0,6,11,8,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141375 : Forces 14 118 14 [1,3,13,0,6,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141376 : Forces 14 118 14 [1,3,0,13,6,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141377 : Forces 14 118 14 [1,3,0,0,6,11,8,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step100852 : Forces 14 118 13 [1,3,0,0,6,11,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141375⟩, step141376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100853 : Forces 14 118 13 [1,3,0,0,6,11,8,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58785 : Forces 14 118 12 [1,3,0,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step100849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100850⟩, step100851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100852⟩, True.intro⟩, step100853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100854 : Forces 14 118 13 [1,3,0,0,6,0,8,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141378 : Forces 14 118 14 [1,3,12,0,6,0,8,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141379 : Forces 14 118 14 [1,3,12,13,6,0,8,10,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step141380 : Forces 14 118 14 [1,3,12,0,6,13,8,10,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141381 : Forces 14 118 14 [1,3,12,0,6,0,8,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100855 : Forces 14 118 13 [1,3,12,0,6,0,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step141378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141379⟩, True.intro⟩, step141380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100856 : Forces 14 118 13 [1,3,0,12,6,0,8,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step100857 : Forces 14 118 13 [1,3,0,0,6,12,8,10,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100858 : Forces 14 118 13 [1,3,0,0,6,0,8,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58786 : Forces 14 118 12 [1,3,0,0,6,0,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step100854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100855⟩, step100856⟩, True.intro⟩, step100857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58787 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31809 : Forces 14 118 11 [1,3,0,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58783⟩, step58784⟩, True.intro⟩, step58785⟩, True.intro⟩, True.intro⟩, step58786⟩, True.intro⟩, step58787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58788 : Forces 14 118 12 [1,3,0,0,6,0,8,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step100859 : Forces 14 118 13 [1,3,11,0,6,0,8,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step100860 : Forces 14 118 13 [1,3,11,12,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd5a86ad25ca41ca9062873103186),(550,p 0x6cd5a86ad25ca41c99062873103186),(31,p 0x366ad435692a520e4c83143188),(168,p 0x366ad431692a4a0e4473143188),(321,p 0x1b356a2a4a0e4473143188),(107,p 0xd9ab515210722398a),(31,p 0x8420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step141382 : Forces 14 118 14 [1,3,11,0,6,12,8,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141383 : Forces 14 118 14 [1,3,11,13,6,12,8,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step182166 : Forces 14 118 17 [1,3,11,0,6,12,8,13,10,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182167 : Forces 14 118 17 [1,3,11,16,6,12,8,13,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step182168 : Forces 14 118 17 [1,3,11,0,6,12,8,13,10,9,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176018 : Forces 14 118 16 [1,3,11,0,6,12,8,13,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step182166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165578 : Forces 14 118 15 [1,3,11,0,6,12,8,13,10,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176018
  decide +kernel

theorem step141384 : Forces 14 118 14 [1,3,11,0,6,12,8,13,10,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165578
  decide +kernel

theorem step141385 : Forces 14 118 14 [1,3,11,0,6,12,8,0,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100861 : Forces 14 118 13 [1,3,11,0,6,12,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step141382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141384⟩, True.intro⟩, True.intro⟩, step141385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141386 : Forces 14 118 14 [1,3,11,0,6,0,8,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141387 : Forces 14 118 14 [1,3,11,13,6,0,8,12,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141388 : Forces 14 118 14 [1,3,11,0,6,13,8,12,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step141389 : Forces 14 118 14 [1,3,11,0,6,0,8,12,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100862 : Forces 14 118 13 [1,3,11,0,6,0,8,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step141386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141387⟩, True.intro⟩, step141388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100863 : Forces 14 118 13 [1,3,11,0,6,0,8,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58789 : Forces 14 118 12 [1,3,11,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step100859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100860⟩, True.intro⟩, step100861⟩, True.intro⟩, step100862⟩, True.intro⟩, True.intro⟩, step100863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58790 : Forces 14 118 12 [1,3,0,11,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step58791 : Forces 14 118 12 [1,3,0,0,6,11,8,0,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step58792 : Forces 14 118 12 [1,3,0,0,6,0,8,11,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58793 : Forces 14 118 12 [1,3,0,0,6,0,8,0,10,9,11,5,2] [] Required := by
  refine priced 10000 [(278,p 0x64a41c990628f2c518828c2),(555,p 0x54a41c890628f2c518828c2),(556,p 0x4c841c78e628b1c318818c2),(278,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step31810 : Forces 14 118 11 [1,3,0,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step58788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58789⟩, step58790⟩, True.intro⟩, step58791⟩, True.intro⟩, step58792⟩, True.intro⟩, True.intro⟩, step58793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58794 : Forces 14 118 12 [1,3,0,0,6,0,8,0,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f34518828c2),(2,p 0x1554941c88e628d24418820c2),(2,p 0x134c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58795 : Forces 14 118 12 [1,3,11,0,6,0,8,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58796 : Forces 14 118 12 [1,3,0,11,6,0,8,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step58797 : Forces 14 118 12 [1,3,0,0,6,11,8,0,0,9,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step58798 : Forces 14 118 12 [1,3,0,0,6,0,8,11,0,9,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58799 : Forces 14 118 12 [1,3,0,0,6,0,8,0,11,9,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x64a41c990628f2c518828c2),(555,p 0x54a41c890628f2c518828c2),(556,p 0x4c841c78e628b1c318818c2),(278,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step31811 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step58794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58795⟩, step58796⟩, True.intro⟩, step58797⟩, True.intro⟩, step58798⟩, step58799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17334 : Forces 14 118 10 [1,3,0,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31806⟩, step31807⟩, True.intro⟩, step31808⟩, True.intro⟩, step31809⟩, step31810⟩, True.intro⟩, step31811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31812 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31813 : Forces 14 118 11 [1,3,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31814 : Forces 14 118 11 [1,3,0,10,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step31815 : Forces 14 118 11 [1,3,0,0,6,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step58800 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step58801 : Forces 14 118 12 [1,3,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step100864 : Forces 14 118 13 [1,3,0,11,6,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100865 : Forces 14 118 13 [1,3,12,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step100866 : Forces 14 118 13 [1,3,0,11,6,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141390 : Forces 14 118 14 [1,3,0,11,6,0,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141391 : Forces 14 118 14 [1,3,13,11,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141392 : Forces 14 118 14 [1,3,0,11,6,13,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141393 : Forces 14 118 14 [1,3,0,11,6,0,8,10,12,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step100867 : Forces 14 118 13 [1,3,0,11,6,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step141390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141391⟩, True.intro⟩, True.intro⟩, step141392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141394 : Forces 14 118 14 [1,3,0,11,6,0,8,10,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141395 : Forces 14 118 14 [1,3,13,11,6,0,8,10,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141396 : Forces 14 118 14 [1,3,0,11,6,13,8,10,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step141397 : Forces 14 118 14 [1,3,0,11,6,0,8,10,13,12,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step100868 : Forces 14 118 13 [1,3,0,11,6,0,8,10,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step141394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141395⟩, True.intro⟩, True.intro⟩, step141396⟩, True.intro⟩, True.intro⟩, step141397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58802 : Forces 14 118 12 [1,3,0,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step100864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100865⟩, True.intro⟩, True.intro⟩, step100866⟩, True.intro⟩, True.intro⟩, step100867⟩, step100868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100869 : Forces 14 118 13 [1,3,0,0,6,11,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step100870 : Forces 14 118 13 [1,3,12,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step100871 : Forces 14 118 13 [1,3,0,12,6,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step141398 : Forces 14 118 14 [1,3,0,0,6,11,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141399 : Forces 14 118 14 [1,3,13,0,6,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141400 : Forces 14 118 14 [1,3,0,13,6,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141401 : Forces 14 118 14 [1,3,0,0,6,11,8,10,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step100872 : Forces 14 118 13 [1,3,0,0,6,11,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step141398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141399⟩, step141400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100873 : Forces 14 118 13 [1,3,0,0,6,11,8,10,0,12,9,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step58803 : Forces 14 118 12 [1,3,0,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step100869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100870⟩, step100871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100872⟩, step100873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100874 : Forces 14 118 13 [1,3,0,0,6,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step100875 : Forces 14 118 13 [1,3,12,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step100876 : Forces 14 118 13 [1,3,0,12,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step100877 : Forces 14 118 13 [1,3,0,0,6,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step100878 : Forces 14 118 13 [1,3,0,0,6,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58804 : Forces 14 118 12 [1,3,0,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step100874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100875⟩, step100876⟩, True.intro⟩, step100877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100879 : Forces 14 118 13 [1,3,0,0,6,0,8,10,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step100880 : Forces 14 118 13 [1,3,12,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step100881 : Forces 14 118 13 [1,3,0,12,6,0,8,10,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step100882 : Forces 14 118 13 [1,3,0,0,6,12,8,10,0,11,9,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step100883 : Forces 14 118 13 [1,3,0,0,6,0,8,10,12,11,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step58805 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step100879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100880⟩, step100881⟩, True.intro⟩, step100882⟩, True.intro⟩, True.intro⟩, step100883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31816 : Forces 14 118 11 [1,3,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step58800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58801⟩, step58802⟩, True.intro⟩, step58803⟩, True.intro⟩, True.intro⟩, step58804⟩, step58805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58806 : Forces 14 118 12 [1,3,0,0,6,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58807 : Forces 14 118 12 [1,3,11,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step100884 : Forces 14 118 13 [1,3,0,11,6,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100885 : Forces 14 118 13 [1,3,12,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141402 : Forces 14 118 14 [1,3,0,11,6,12,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step141403 : Forces 14 118 14 [1,3,13,11,6,12,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176019 : Forces 14 118 16 [1,3,0,11,6,12,8,13,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176020 : Forces 14 118 16 [1,3,15,11,6,12,8,13,10,0,9,5,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step176021 : Forces 14 118 16 [1,3,0,11,6,12,8,13,10,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step165579 : Forces 14 118 15 [1,3,0,11,6,12,8,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141404 : Forces 14 118 14 [1,3,0,11,6,12,8,13,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165579
  decide +kernel

theorem step141405 : Forces 14 118 14 [1,3,0,11,6,12,8,0,10,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step100886 : Forces 14 118 13 [1,3,0,11,6,12,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141404⟩, True.intro⟩, step141405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141406 : Forces 14 118 14 [1,3,0,11,6,0,8,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141407 : Forces 14 118 14 [1,3,13,11,6,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141408 : Forces 14 118 14 [1,3,0,11,6,13,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141409 : Forces 14 118 14 [1,3,0,11,6,0,8,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step100887 : Forces 14 118 13 [1,3,0,11,6,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141407⟩, True.intro⟩, True.intro⟩, step141408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100888 : Forces 14 118 13 [1,3,0,11,6,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58808 : Forces 14 118 12 [1,3,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step100884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100885⟩, True.intro⟩, True.intro⟩, step100886⟩, True.intro⟩, step100887⟩, True.intro⟩, step100888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100889 : Forces 14 118 13 [1,3,0,0,6,11,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step100890 : Forces 14 118 13 [1,3,12,0,6,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141410 : Forces 14 118 14 [1,3,0,12,6,11,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step141411 : Forces 14 118 14 [1,3,13,12,6,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176022 : Forces 14 118 16 [1,3,0,12,6,11,8,13,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176023 : Forces 14 118 16 [1,3,15,12,6,11,8,13,10,0,9,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step176024 : Forces 14 118 16 [1,3,0,12,6,11,8,13,10,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step165580 : Forces 14 118 15 [1,3,0,12,6,11,8,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141412 : Forces 14 118 14 [1,3,0,12,6,11,8,13,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165580
  decide +kernel

theorem step141413 : Forces 14 118 14 [1,3,0,12,6,11,8,0,10,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step100891 : Forces 14 118 13 [1,3,0,12,6,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141412⟩, True.intro⟩, step141413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141414 : Forces 14 118 14 [1,3,0,0,6,11,8,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141415 : Forces 14 118 14 [1,3,13,0,6,11,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141416 : Forces 14 118 14 [1,3,0,13,6,11,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141417 : Forces 14 118 14 [1,3,0,0,6,11,8,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step100892 : Forces 14 118 13 [1,3,0,0,6,11,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141415⟩, step141416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100893 : Forces 14 118 13 [1,3,0,0,6,11,8,0,10,12,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step58809 : Forces 14 118 12 [1,3,0,0,6,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step100889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100890⟩, step100891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100892⟩, True.intro⟩, step100893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100894 : Forces 14 118 13 [1,3,0,0,6,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step100895 : Forces 14 118 13 [1,3,12,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141418 : Forces 14 118 14 [1,3,0,12,6,0,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141419 : Forces 14 118 14 [1,3,13,12,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141420 : Forces 14 118 14 [1,3,0,12,6,13,8,11,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141421 : Forces 14 118 14 [1,3,0,12,6,0,8,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step100896 : Forces 14 118 13 [1,3,0,12,6,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141419⟩, True.intro⟩, True.intro⟩, step141420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141422 : Forces 14 118 14 [1,3,0,0,6,12,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141423 : Forces 14 118 14 [1,3,13,0,6,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141424 : Forces 14 118 14 [1,3,0,13,6,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141425 : Forces 14 118 14 [1,3,0,0,6,12,8,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step100897 : Forces 14 118 13 [1,3,0,0,6,12,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141423⟩, step141424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100898 : Forces 14 118 13 [1,3,0,0,6,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58810 : Forces 14 118 12 [1,3,0,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step100894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100895⟩, step100896⟩, True.intro⟩, step100897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58811 : Forces 14 118 12 [1,3,0,0,6,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 10000 [(278,p 0x64a41c990628f2c518828c2),(555,p 0x54a41c890628f2c518828c2),(556,p 0x4c841c78e628b1c318818c2),(278,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step31817 : Forces 14 118 11 [1,3,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step58806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58807⟩, step58808⟩, True.intro⟩, step58809⟩, True.intro⟩, step58810⟩, True.intro⟩, step58811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58812 : Forces 14 118 12 [1,3,0,0,6,0,8,0,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f34518828c2),(2,p 0x1554941c88e628d24418820c2),(2,p 0x134c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58813 : Forces 14 118 12 [1,3,11,0,6,0,8,0,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step58814 : Forces 14 118 12 [1,3,0,11,6,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 33 [(1,p 0xdae520e4c831439882c518828c2),(2,p 0xdaa4a0e44831439882c518828c2),(2,p 0x55321071e398a1c318818c2)] ?_
  decide +kernel

theorem step58815 : Forces 14 118 12 [1,3,0,0,6,11,8,0,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step58816 : Forces 14 118 12 [1,3,0,0,6,0,8,11,0,10,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58817 : Forces 14 118 12 [1,3,0,0,6,0,8,0,11,10,9,5,2] [] Required := by
  refine priced 10000 [(278,p 0x64a41c990628f2c518828c2),(555,p 0x54a41c890628f2c518828c2),(556,p 0x4c841c78e628b1c318818c2),(278,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step31818 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step58812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58813⟩, step58814⟩, True.intro⟩, step58815⟩, True.intro⟩, step58816⟩, step58817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17335 : Forces 14 118 10 [1,3,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step31812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31813⟩, step31814⟩, True.intro⟩, step31815⟩, True.intro⟩, step31816⟩, step31817⟩, step31818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17336 : Forces 14 118 10 [1,3,0,0,6,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
