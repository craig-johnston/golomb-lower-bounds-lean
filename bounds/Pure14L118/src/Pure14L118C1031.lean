import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42989 : Forces 14 118 11 [3,1,0,0,0,0,9,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step42990 : Forces 14 118 11 [3,1,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x366a9254941c99e68a41852082902),(1,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step82194 : Forces 14 118 12 [3,1,0,10,0,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step82195 : Forces 14 118 12 [3,1,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130586 : Forces 14 118 13 [3,1,0,10,11,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130587 : Forces 14 118 13 [3,1,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130588 : Forces 14 118 13 [3,1,0,10,11,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step130589 : Forces 14 118 13 [3,1,0,10,11,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130590 : Forces 14 118 13 [3,1,0,10,11,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step82196 : Forces 14 118 12 [3,1,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130587⟩, True.intro⟩, True.intro⟩, step130588⟩, True.intro⟩, step130589⟩, True.intro⟩, step130590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130591 : Forces 14 118 13 [3,1,0,10,0,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130592 : Forces 14 118 13 [3,1,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130593 : Forces 14 118 13 [3,1,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step173086 : Forces 14 118 15 [3,1,0,10,0,11,9,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173087 : Forces 14 118 15 [3,1,14,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184769 : Forces 14 118 17 [3,1,0,10,14,11,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184770 : Forces 14 118 17 [3,1,16,10,14,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step184771 : Forces 14 118 17 [3,1,0,10,14,11,9,12,6,16,8,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step180433 : Forces 14 118 16 [3,1,0,10,14,11,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173088 : Forces 14 118 15 [3,1,0,10,14,11,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180433
  decide +kernel

theorem step173089 : Forces 14 118 15 [3,1,0,10,0,11,9,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step159487 : Forces 14 118 14 [3,1,0,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173087⟩, True.intro⟩, step173088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130594 : Forces 14 118 13 [3,1,0,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159487
  decide +kernel

theorem step130595 : Forces 14 118 13 [3,1,0,10,0,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82197 : Forces 14 118 12 [3,1,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130592⟩, True.intro⟩, step130593⟩, True.intro⟩, True.intro⟩, step130594⟩, True.intro⟩, step130595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130596 : Forces 14 118 13 [3,1,0,10,0,0,9,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130597 : Forces 14 118 13 [3,1,12,10,0,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173090 : Forces 14 118 15 [3,1,0,10,12,0,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step173091 : Forces 14 118 15 [3,1,14,10,12,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173092 : Forces 14 118 15 [3,1,0,10,12,14,9,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step173093 : Forces 14 118 15 [3,1,0,10,12,0,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159488 : Forces 14 118 14 [3,1,0,10,12,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173091⟩, True.intro⟩, True.intro⟩, step173092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130598 : Forces 14 118 13 [3,1,0,10,12,0,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159488
  decide +kernel

theorem step173094 : Forces 14 118 15 [3,1,0,10,0,12,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173095 : Forces 14 118 15 [3,1,14,10,0,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173096 : Forces 14 118 15 [3,1,0,10,14,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step173097 : Forces 14 118 15 [3,1,0,10,0,12,9,11,6,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step159489 : Forces 14 118 14 [3,1,0,10,0,12,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173095⟩, True.intro⟩, step173096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130599 : Forces 14 118 13 [3,1,0,10,0,12,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159489
  decide +kernel

theorem step130600 : Forces 14 118 13 [3,1,0,10,0,0,9,11,6,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step82198 : Forces 14 118 12 [3,1,0,10,0,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130597⟩, True.intro⟩, step130598⟩, step130599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82199 : Forces 14 118 12 [3,1,0,10,0,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42991 : Forces 14 118 11 [3,1,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82195⟩, True.intro⟩, step82196⟩, step82197⟩, True.intro⟩, step82198⟩, True.intro⟩, step82199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82200 : Forces 14 118 12 [3,1,0,0,10,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step82201 : Forces 14 118 12 [3,1,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130601 : Forces 14 118 13 [3,1,0,11,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130602 : Forces 14 118 13 [3,1,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130603 : Forces 14 118 13 [3,1,0,11,10,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step130604 : Forces 14 118 13 [3,1,0,11,10,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130605 : Forces 14 118 13 [3,1,0,11,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step82202 : Forces 14 118 12 [3,1,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130602⟩, True.intro⟩, True.intro⟩, step130603⟩, True.intro⟩, step130604⟩, True.intro⟩, step130605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130606 : Forces 14 118 13 [3,1,0,0,10,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130607 : Forces 14 118 13 [3,1,12,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173098 : Forces 14 118 15 [3,1,0,12,10,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173099 : Forces 14 118 15 [3,1,14,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173100 : Forces 14 118 15 [3,1,0,12,10,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step173101 : Forces 14 118 15 [3,1,0,12,10,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159490 : Forces 14 118 14 [3,1,0,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173100⟩, True.intro⟩, step173101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130608 : Forces 14 118 13 [3,1,0,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159490
  decide +kernel

theorem step130609 : Forces 14 118 13 [3,1,0,0,10,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step130610 : Forces 14 118 13 [3,1,0,0,10,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82203 : Forces 14 118 12 [3,1,0,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130607⟩, step130608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130609⟩, True.intro⟩, step130610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130611 : Forces 14 118 13 [3,1,0,0,10,0,9,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step130612 : Forces 14 118 13 [3,1,12,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173102 : Forces 14 118 15 [3,1,0,12,10,0,9,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step173103 : Forces 14 118 15 [3,1,14,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184772 : Forces 14 118 17 [3,1,0,12,10,14,9,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184773 : Forces 14 118 17 [3,1,16,12,10,14,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step184774 : Forces 14 118 17 [3,1,0,12,10,14,9,11,6,16,8,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step180434 : Forces 14 118 16 [3,1,0,12,10,14,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173104 : Forces 14 118 15 [3,1,0,12,10,14,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180434
  decide +kernel

theorem step173105 : Forces 14 118 15 [3,1,0,12,10,0,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159491 : Forces 14 118 14 [3,1,0,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173103⟩, True.intro⟩, True.intro⟩, step173104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130613 : Forces 14 118 13 [3,1,0,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159491
  decide +kernel

theorem step130614 : Forces 14 118 13 [3,1,0,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step130615 : Forces 14 118 13 [3,1,0,0,10,0,9,11,6,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step82204 : Forces 14 118 12 [3,1,0,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130612⟩, step130613⟩, True.intro⟩, step130614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82205 : Forces 14 118 12 [3,1,0,0,10,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42992 : Forces 14 118 11 [3,1,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82201⟩, step82202⟩, True.intro⟩, step82203⟩, True.intro⟩, step82204⟩, True.intro⟩, step82205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82206 : Forces 14 118 12 [3,1,0,0,0,10,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step82207 : Forces 14 118 12 [3,1,11,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130616 : Forces 14 118 13 [3,1,0,11,0,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130617 : Forces 14 118 13 [3,1,12,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173106 : Forces 14 118 15 [3,1,0,11,12,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173107 : Forces 14 118 15 [3,1,14,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173108 : Forces 14 118 15 [3,1,0,11,12,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173109 : Forces 14 118 15 [3,1,0,11,12,10,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step159492 : Forces 14 118 14 [3,1,0,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173108⟩, True.intro⟩, step173109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130618 : Forces 14 118 13 [3,1,0,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159492
  decide +kernel

theorem step173110 : Forces 14 118 15 [3,1,0,11,0,10,9,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173111 : Forces 14 118 15 [3,1,14,11,0,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184775 : Forces 14 118 17 [3,1,0,11,14,10,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184776 : Forces 14 118 17 [3,1,16,11,14,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step184777 : Forces 14 118 17 [3,1,0,11,14,10,9,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180435 : Forces 14 118 16 [3,1,0,11,14,10,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173112 : Forces 14 118 15 [3,1,0,11,14,10,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180435
  decide +kernel

theorem step173113 : Forces 14 118 15 [3,1,0,11,0,10,9,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step159493 : Forces 14 118 14 [3,1,0,11,0,10,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173111⟩, True.intro⟩, step173112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130619 : Forces 14 118 13 [3,1,0,11,0,10,9,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159493
  decide +kernel

theorem step130620 : Forces 14 118 13 [3,1,0,11,0,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82208 : Forces 14 118 12 [3,1,0,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130617⟩, True.intro⟩, step130618⟩, True.intro⟩, True.intro⟩, step130619⟩, True.intro⟩, step130620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130621 : Forces 14 118 13 [3,1,0,0,11,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130622 : Forces 14 118 13 [3,1,12,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173114 : Forces 14 118 15 [3,1,0,12,11,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173115 : Forces 14 118 15 [3,1,14,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173116 : Forces 14 118 15 [3,1,0,12,11,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173117 : Forces 14 118 15 [3,1,0,12,11,10,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step159494 : Forces 14 118 14 [3,1,0,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173116⟩, True.intro⟩, step173117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130623 : Forces 14 118 13 [3,1,0,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159494
  decide +kernel

theorem step130624 : Forces 14 118 13 [3,1,0,0,11,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step130625 : Forces 14 118 13 [3,1,0,0,11,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step82209 : Forces 14 118 12 [3,1,0,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130622⟩, step130623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130624⟩, True.intro⟩, step130625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82210 : Forces 14 118 12 [3,1,0,0,0,10,9,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd52452903cd24418820c2),(1429,p 0x52943491c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step82211 : Forces 14 118 12 [3,1,0,0,0,10,9,0,6,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step42993 : Forces 14 118 11 [3,1,0,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82207⟩, step82208⟩, step82209⟩, True.intro⟩, True.intro⟩, step82210⟩, True.intro⟩, step82211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42994 : Forces 14 118 11 [3,1,0,0,0,0,9,10,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a39344f2c518828c2),(834,p 0x14a50f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step42995 : Forces 14 118 11 [3,1,0,0,0,0,9,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step22652 : Forces 14 118 10 [3,1,0,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42990⟩, step42991⟩, step42992⟩, step42993⟩, True.intro⟩, step42994⟩, True.intro⟩, step42995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22653 : Forces 14 118 10 [3,1,0,0,0,0,0,9,6,0,8,5,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step22654 : Forces 14 118 10 [3,1,0,0,0,0,0,0,6,9,8,5,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step12167 : Forces 14 118 9 [3,1,0,0,0,0,0,0,0,6,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step12168 : Forces 14 118 9 [3,1,8,0,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b2689e6962108)] ?_
  decide +kernel

theorem step12169 : Forces 14 118 9 [3,1,0,8,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
