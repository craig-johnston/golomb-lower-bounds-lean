import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37990 : Forces 14 118 11 [1,6,0,0,4,0,9,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71796 : Forces 14 118 12 [1,6,10,0,4,0,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step71797 : Forces 14 118 12 [1,6,10,11,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step118691 : Forces 14 118 13 [1,6,10,0,4,11,9,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step118692 : Forces 14 118 13 [1,6,10,12,4,11,9,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118693 : Forces 14 118 13 [1,6,10,0,4,11,9,12,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118694 : Forces 14 118 13 [1,6,10,0,4,11,9,0,8,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118695 : Forces 14 118 13 [1,6,10,0,4,11,9,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71798 : Forces 14 118 12 [1,6,10,0,4,11,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118693⟩, True.intro⟩, step118694⟩, step118695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118696 : Forces 14 118 13 [1,6,10,0,4,0,9,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118697 : Forces 14 118 13 [1,6,10,12,4,0,9,11,8,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step118698 : Forces 14 118 13 [1,6,10,0,4,12,9,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step118699 : Forces 14 118 13 [1,6,10,0,4,0,9,11,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118700 : Forces 14 118 13 [1,6,10,0,4,0,9,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71799 : Forces 14 118 12 [1,6,10,0,4,0,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118697⟩, True.intro⟩, step118698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118699⟩, step118700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118701 : Forces 14 118 13 [1,6,10,0,4,0,9,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118702 : Forces 14 118 13 [1,6,10,12,4,0,9,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118703 : Forces 14 118 13 [1,6,10,0,4,12,9,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153172 : Forces 14 118 14 [1,6,10,0,4,0,9,12,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153173 : Forces 14 118 14 [1,6,10,13,4,0,9,12,8,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step153174 : Forces 14 118 14 [1,6,10,0,4,13,9,12,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step153175 : Forces 14 118 14 [1,6,10,0,4,0,9,12,8,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118704 : Forces 14 118 13 [1,6,10,0,4,0,9,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step153172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153173⟩, True.intro⟩, step153174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118705 : Forces 14 118 13 [1,6,10,0,4,0,9,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71800 : Forces 14 118 12 [1,6,10,0,4,0,9,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step118701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118702⟩, True.intro⟩, step118703⟩, True.intro⟩, step118704⟩, True.intro⟩, True.intro⟩, step118705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71801 : Forces 14 118 12 [1,6,10,0,4,0,9,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37991 : Forces 14 118 11 [1,6,10,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71797⟩, True.intro⟩, step71798⟩, True.intro⟩, step71799⟩, True.intro⟩, step71800⟩, step71801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71802 : Forces 14 118 12 [1,6,0,10,4,0,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71803 : Forces 14 118 12 [1,6,11,10,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step71804 : Forces 14 118 12 [1,6,0,10,4,11,9,0,8,0,0,3,2] [] Required := by
  refine priced 41 [(2,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step118706 : Forces 14 118 13 [1,6,0,10,4,0,9,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118707 : Forces 14 118 13 [1,6,12,10,4,0,9,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118708 : Forces 14 118 13 [1,6,0,10,4,12,9,11,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step118709 : Forces 14 118 13 [1,6,0,10,4,0,9,11,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step153176 : Forces 14 118 14 [1,6,0,10,4,0,9,11,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step153177 : Forces 14 118 14 [1,6,13,10,4,0,9,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step153178 : Forces 14 118 14 [1,6,0,10,4,13,9,11,8,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step153179 : Forces 14 118 14 [1,6,0,10,4,0,9,11,8,13,12,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step118710 : Forces 14 118 13 [1,6,0,10,4,0,9,11,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step153176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153177⟩, True.intro⟩, True.intro⟩, step153178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71805 : Forces 14 118 12 [1,6,0,10,4,0,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118707⟩, True.intro⟩, True.intro⟩, step118708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118709⟩, step118710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71806 : Forces 14 118 12 [1,6,0,10,4,0,9,0,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step71807 : Forces 14 118 12 [1,6,0,10,4,0,9,0,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37992 : Forces 14 118 11 [1,6,0,10,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71803⟩, True.intro⟩, True.intro⟩, step71804⟩, True.intro⟩, step71805⟩, True.intro⟩, step71806⟩, step71807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71808 : Forces 14 118 12 [1,6,0,0,4,10,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step118711 : Forces 14 118 13 [1,6,11,0,4,10,9,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step118712 : Forces 14 118 13 [1,6,11,12,4,10,9,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step118713 : Forces 14 118 13 [1,6,11,0,4,10,9,12,8,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354914a40a51c78c41852082902),(1333,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step153180 : Forces 14 118 14 [1,6,11,0,4,10,9,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153181 : Forces 14 118 14 [1,6,11,13,4,10,9,0,8,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step153182 : Forces 14 118 14 [1,6,11,0,4,10,9,13,8,12,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9ab50d5a478c41852082902),(1333,p 0xd5ac2908)] ?_
  decide +kernel

theorem step153183 : Forces 14 118 14 [1,6,11,0,4,10,9,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118714 : Forces 14 118 13 [1,6,11,0,4,10,9,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step153180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153182⟩, True.intro⟩, True.intro⟩, step153183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118715 : Forces 14 118 13 [1,6,11,0,4,10,9,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71809 : Forces 14 118 12 [1,6,11,0,4,10,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118713⟩, True.intro⟩, step118714⟩, step118715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71810 : Forces 14 118 12 [1,6,0,11,4,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 41 [(2,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step71811 : Forces 14 118 12 [1,6,0,0,4,10,9,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step71812 : Forces 14 118 12 [1,6,0,0,4,10,9,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step71813 : Forces 14 118 12 [1,6,0,0,4,10,9,0,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step37993 : Forces 14 118 11 [1,6,0,0,4,10,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71809⟩, step71810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71811⟩, True.intro⟩, step71812⟩, step71813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71814 : Forces 14 118 12 [1,6,0,0,4,0,9,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step71815 : Forces 14 118 12 [1,6,11,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step118716 : Forces 14 118 13 [1,6,0,11,4,0,9,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118717 : Forces 14 118 13 [1,6,12,11,4,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118718 : Forces 14 118 13 [1,6,0,11,4,12,9,10,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118719 : Forces 14 118 13 [1,6,0,11,4,0,9,10,8,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118720 : Forces 14 118 13 [1,6,0,11,4,0,9,10,8,0,12,3,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step71816 : Forces 14 118 12 [1,6,0,11,4,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118717⟩, True.intro⟩, True.intro⟩, step118718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118719⟩, step118720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71817 : Forces 14 118 12 [1,6,0,0,4,11,9,10,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step71818 : Forces 14 118 12 [1,6,0,0,4,0,9,10,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step118721 : Forces 14 118 13 [1,6,0,0,4,0,9,10,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118722 : Forces 14 118 13 [1,6,12,0,4,0,9,10,8,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118723 : Forces 14 118 13 [1,6,0,12,4,0,9,10,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118724 : Forces 14 118 13 [1,6,0,0,4,12,9,10,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118725 : Forces 14 118 13 [1,6,0,0,4,0,9,10,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step71819 : Forces 14 118 12 [1,6,0,0,4,0,9,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step118721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118722⟩, step118723⟩, True.intro⟩, step118724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37994 : Forces 14 118 11 [1,6,0,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71815⟩, step71816⟩, True.intro⟩, step71817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71818⟩, step71819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71820 : Forces 14 118 12 [1,6,0,0,4,0,9,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71821 : Forces 14 118 12 [1,6,11,0,4,0,9,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step71822 : Forces 14 118 12 [1,6,0,11,4,0,9,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step118726 : Forces 14 118 13 [1,6,0,0,4,11,9,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step118727 : Forces 14 118 13 [1,6,12,0,4,11,9,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step118728 : Forces 14 118 13 [1,6,0,12,4,11,9,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118729 : Forces 14 118 13 [1,6,0,0,4,11,9,12,8,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118730 : Forces 14 118 13 [1,6,0,0,4,11,9,0,8,10,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step71823 : Forces 14 118 12 [1,6,0,0,4,11,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step118726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118727⟩, step118728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118729⟩, True.intro⟩, True.intro⟩, step118730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71824 : Forces 14 118 12 [1,6,0,0,4,0,9,11,8,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step71825 : Forces 14 118 12 [1,6,0,0,4,0,9,0,8,10,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step37995 : Forces 14 118 11 [1,6,0,0,4,0,9,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step71820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71821⟩, step71822⟩, True.intro⟩, step71823⟩, True.intro⟩, step71824⟩, True.intro⟩, True.intro⟩, step71825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71826 : Forces 14 118 12 [1,6,0,0,4,0,9,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step118731 : Forces 14 118 13 [1,6,11,0,4,0,9,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step118732 : Forces 14 118 13 [1,6,11,12,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step118733 : Forces 14 118 13 [1,6,11,0,4,12,9,0,8,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x14a5084202908),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step169939 : Forces 14 118 15 [1,6,11,0,4,0,9,12,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step169940 : Forces 14 118 15 [1,6,11,14,4,0,9,12,8,0,10,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step169941 : Forces 14 118 15 [1,6,11,0,4,14,9,12,8,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step169942 : Forces 14 118 15 [1,6,11,0,4,0,9,12,8,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step153184 : Forces 14 118 14 [1,6,11,0,4,0,9,12,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169940⟩, True.intro⟩, step169941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118734 : Forces 14 118 13 [1,6,11,0,4,0,9,12,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153184
  decide +kernel

theorem step118735 : Forces 14 118 13 [1,6,11,0,4,0,9,0,8,12,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step71827 : Forces 14 118 12 [1,6,11,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step118731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118732⟩, True.intro⟩, step118733⟩, True.intro⟩, step118734⟩, True.intro⟩, step118735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71828 : Forces 14 118 12 [1,6,0,11,4,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step71829 : Forces 14 118 12 [1,6,0,0,4,11,9,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step118736 : Forces 14 118 13 [1,6,0,0,4,0,9,11,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118737 : Forces 14 118 13 [1,6,12,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step169943 : Forces 14 118 15 [1,6,0,12,4,0,9,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169944 : Forces 14 118 15 [1,6,14,12,4,0,9,11,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step169945 : Forces 14 118 15 [1,6,0,12,4,14,9,11,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step169946 : Forces 14 118 15 [1,6,0,12,4,0,9,11,8,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step153185 : Forces 14 118 14 [1,6,0,12,4,0,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169944⟩, True.intro⟩, True.intro⟩, step169945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118738 : Forces 14 118 13 [1,6,0,12,4,0,9,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153185
  decide +kernel

theorem step169947 : Forces 14 118 15 [1,6,0,0,4,12,9,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step169948 : Forces 14 118 15 [1,6,14,0,4,12,9,11,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step169949 : Forces 14 118 15 [1,6,0,14,4,12,9,11,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step169950 : Forces 14 118 15 [1,6,0,0,4,12,9,11,8,14,10,3,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step153186 : Forces 14 118 14 [1,6,0,0,4,12,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169948⟩, step169949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118739 : Forces 14 118 13 [1,6,0,0,4,12,9,11,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153186
  decide +kernel

theorem step118740 : Forces 14 118 13 [1,6,0,0,4,0,9,11,8,12,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step71830 : Forces 14 118 12 [1,6,0,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step118736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118737⟩, step118738⟩, True.intro⟩, step118739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71831 : Forces 14 118 12 [1,6,0,0,4,0,9,0,8,11,10,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step37996 : Forces 14 118 11 [1,6,0,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step71826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71827⟩, step71828⟩, True.intro⟩, step71829⟩, True.intro⟩, step71830⟩, True.intro⟩, step71831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20423 : Forces 14 118 10 [1,6,0,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37991⟩, step37992⟩, True.intro⟩, step37993⟩, True.intro⟩, step37994⟩, True.intro⟩, step37995⟩, step37996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37997 : Forces 14 118 11 [1,6,0,0,4,0,0,9,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step37998 : Forces 14 118 11 [1,6,10,0,4,0,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step71832 : Forces 14 118 12 [1,6,0,10,4,0,0,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step71833 : Forces 14 118 12 [1,6,11,10,4,0,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step71834 : Forces 14 118 12 [1,6,0,10,4,11,0,9,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step118741 : Forces 14 118 13 [1,6,0,10,4,0,11,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118742 : Forces 14 118 13 [1,6,12,10,4,0,11,9,8,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step118743 : Forces 14 118 13 [1,6,0,10,4,12,11,9,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step118744 : Forces 14 118 13 [1,6,0,10,4,0,11,9,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118745 : Forces 14 118 13 [1,6,0,10,4,0,11,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71835 : Forces 14 118 12 [1,6,0,10,4,0,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118742⟩, True.intro⟩, True.intro⟩, step118743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118744⟩, step118745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71836 : Forces 14 118 12 [1,6,0,10,4,0,0,9,8,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step71837 : Forces 14 118 12 [1,6,0,10,4,0,0,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37999 : Forces 14 118 11 [1,6,0,10,4,0,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71833⟩, True.intro⟩, True.intro⟩, step71834⟩, step71835⟩, True.intro⟩, True.intro⟩, step71836⟩, step71837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71838 : Forces 14 118 12 [1,6,0,0,4,10,0,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step71839 : Forces 14 118 12 [1,6,11,0,4,10,0,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step71840 : Forces 14 118 12 [1,6,0,11,4,10,0,9,8,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step118746 : Forces 14 118 13 [1,6,0,0,4,10,11,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step153187 : Forces 14 118 14 [1,6,12,0,4,10,11,9,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153188 : Forces 14 118 14 [1,6,12,13,4,10,11,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step153189 : Forces 14 118 14 [1,6,12,0,4,10,11,9,8,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step153190 : Forces 14 118 14 [1,6,12,0,4,10,11,9,8,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118747 : Forces 14 118 13 [1,6,12,0,4,10,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step153187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153189⟩, step153190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118748 : Forces 14 118 13 [1,6,0,12,4,10,11,9,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step118749 : Forces 14 118 13 [1,6,0,0,4,10,11,9,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118750 : Forces 14 118 13 [1,6,0,0,4,10,11,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71841 : Forces 14 118 12 [1,6,0,0,4,10,11,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118747⟩, step118748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118749⟩, step118750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71842 : Forces 14 118 12 [1,6,0,0,4,10,0,9,8,11,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step71843 : Forces 14 118 12 [1,6,0,0,4,10,0,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38000 : Forces 14 118 11 [1,6,0,0,4,10,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71839⟩, step71840⟩, True.intro⟩, True.intro⟩, step71841⟩, True.intro⟩, True.intro⟩, step71842⟩, step71843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71844 : Forces 14 118 12 [1,6,0,0,4,0,10,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step71845 : Forces 14 118 12 [1,6,11,0,4,0,10,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step118751 : Forces 14 118 13 [1,6,0,11,4,0,10,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118752 : Forces 14 118 13 [1,6,12,11,4,0,10,9,8,0,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step118753 : Forces 14 118 13 [1,6,0,11,4,12,10,9,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118754 : Forces 14 118 13 [1,6,0,11,4,0,10,9,8,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118755 : Forces 14 118 13 [1,6,0,11,4,0,10,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71846 : Forces 14 118 12 [1,6,0,11,4,0,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118752⟩, True.intro⟩, True.intro⟩, step118753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118754⟩, step118755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118756 : Forces 14 118 13 [1,6,0,0,4,11,10,9,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step118757 : Forces 14 118 13 [1,6,12,0,4,11,10,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118758 : Forces 14 118 13 [1,6,0,12,4,11,10,9,8,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118759 : Forces 14 118 13 [1,6,0,0,4,11,10,9,8,12,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad2356816b39134618830c2),(1,p 0x366ad435691ab40f34518828c2)] ?_
  decide +kernel

theorem step118760 : Forces 14 118 13 [1,6,0,0,4,11,10,9,8,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71847 : Forces 14 118 12 [1,6,0,0,4,11,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step118756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118757⟩, step118758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118759⟩, step118760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71848 : Forces 14 118 12 [1,6,0,0,4,0,10,9,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step118761 : Forces 14 118 13 [1,6,0,0,4,0,10,9,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118762 : Forces 14 118 13 [1,6,12,0,4,0,10,9,8,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118763 : Forces 14 118 13 [1,6,0,12,4,0,10,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118764 : Forces 14 118 13 [1,6,0,0,4,12,10,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118765 : Forces 14 118 13 [1,6,0,0,4,0,10,9,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step71849 : Forces 14 118 12 [1,6,0,0,4,0,10,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step118761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118762⟩, step118763⟩, True.intro⟩, step118764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38001 : Forces 14 118 11 [1,6,0,0,4,0,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step71844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71845⟩, step71846⟩, True.intro⟩, step71847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71848⟩, step71849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38002 : Forces 14 118 11 [1,6,0,0,4,0,0,9,8,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step71850 : Forces 14 118 12 [1,6,0,0,4,0,0,9,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step71851 : Forces 14 118 12 [1,6,11,0,4,0,0,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step71852 : Forces 14 118 12 [1,6,0,11,4,0,0,9,8,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step71853 : Forces 14 118 12 [1,6,0,0,4,11,0,9,8,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step118766 : Forces 14 118 13 [1,6,0,0,4,0,11,9,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118767 : Forces 14 118 13 [1,6,12,0,4,0,11,9,8,0,10,3,2] [] Required := by
  refine priced 9998 [(588,p 0xd9aa48d520528e4c931468a41852082902),(2353,p 0x52943463142908)] ?_
  decide +kernel

theorem step169951 : Forces 14 118 15 [1,6,0,12,4,0,11,9,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169952 : Forces 14 118 15 [1,6,14,12,4,0,11,9,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step169953 : Forces 14 118 15 [1,6,0,12,4,14,11,9,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step169954 : Forces 14 118 15 [1,6,0,12,4,0,11,9,8,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step153191 : Forces 14 118 14 [1,6,0,12,4,0,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169952⟩, True.intro⟩, True.intro⟩, step169953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118768 : Forces 14 118 13 [1,6,0,12,4,0,11,9,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153191
  decide +kernel

theorem step118769 : Forces 14 118 13 [1,6,0,0,4,12,11,9,8,0,10,3,2] [] Required := by
  refine priced 10004 [(345,p 0x366a92354814a39134518828c2),(345,p 0x366a92354814a38f34518828c2),(1034,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step118770 : Forces 14 118 13 [1,6,0,0,4,0,11,9,8,12,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step71854 : Forces 14 118 12 [1,6,0,0,4,0,11,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step118766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118767⟩, step118768⟩, True.intro⟩, step118769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71855 : Forces 14 118 12 [1,6,0,0,4,0,0,9,8,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step38003 : Forces 14 118 11 [1,6,0,0,4,0,0,9,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step71850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71851⟩, step71852⟩, True.intro⟩, step71853⟩, step71854⟩, True.intro⟩, True.intro⟩, step71855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20424 : Forces 14 118 10 [1,6,0,0,4,0,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step37997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37998⟩, step37999⟩, True.intro⟩, step38000⟩, step38001⟩, True.intro⟩, True.intro⟩, step38002⟩, step38003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38004 : Forces 14 118 11 [1,6,0,0,4,0,0,0,8,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step38005 : Forces 14 118 11 [1,6,10,0,4,0,0,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step38006 : Forces 14 118 11 [1,6,0,10,4,0,0,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step71856 : Forces 14 118 12 [1,6,0,0,4,10,0,0,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step71857 : Forces 14 118 12 [1,6,11,0,4,10,0,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step71858 : Forces 14 118 12 [1,6,0,11,4,10,0,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step118771 : Forces 14 118 13 [1,6,0,0,4,10,11,0,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step153192 : Forces 14 118 14 [1,6,12,0,4,10,11,0,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153193 : Forces 14 118 14 [1,6,12,13,4,10,11,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step153194 : Forces 14 118 14 [1,6,12,0,4,10,11,13,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step153195 : Forces 14 118 14 [1,6,12,0,4,10,11,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118772 : Forces 14 118 13 [1,6,12,0,4,10,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step153192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153194⟩, True.intro⟩, True.intro⟩, step153195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118773 : Forces 14 118 13 [1,6,0,12,4,10,11,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118774 : Forces 14 118 13 [1,6,0,0,4,10,11,12,8,9,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad2356816b39134618830c2),(1,p 0x366ad435691ab40f34518828c2)] ?_
  decide +kernel

theorem step118775 : Forces 14 118 13 [1,6,0,0,4,10,11,0,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step71859 : Forces 14 118 12 [1,6,0,0,4,10,11,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step118771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118772⟩, step118773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118774⟩, True.intro⟩, True.intro⟩, step118775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71860 : Forces 14 118 12 [1,6,0,0,4,10,0,11,8,9,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step71861 : Forces 14 118 12 [1,6,0,0,4,10,0,0,8,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38007 : Forces 14 118 11 [1,6,0,0,4,10,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step71856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71857⟩, step71858⟩, True.intro⟩, True.intro⟩, step71859⟩, step71860⟩, True.intro⟩, True.intro⟩, step71861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71862 : Forces 14 118 12 [1,6,0,0,4,0,10,0,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71863 : Forces 14 118 12 [1,6,11,0,4,0,10,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step71864 : Forces 14 118 12 [1,6,0,11,4,0,10,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step118776 : Forces 14 118 13 [1,6,0,0,4,11,10,0,8,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step153196 : Forces 14 118 14 [1,6,12,0,4,11,10,0,8,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153197 : Forces 14 118 14 [1,6,12,13,4,11,10,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step153198 : Forces 14 118 14 [1,6,12,0,4,11,10,13,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step153199 : Forces 14 118 14 [1,6,12,0,4,11,10,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118777 : Forces 14 118 13 [1,6,12,0,4,11,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step153196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153198⟩, True.intro⟩, True.intro⟩, step153199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118778 : Forces 14 118 13 [1,6,0,12,4,11,10,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118779 : Forces 14 118 13 [1,6,0,0,4,11,10,12,8,9,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad2356816b39134618830c2),(1,p 0x366ad435691ab40f34518828c2)] ?_
  decide +kernel

theorem step118780 : Forces 14 118 13 [1,6,0,0,4,11,10,0,8,9,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step71865 : Forces 14 118 12 [1,6,0,0,4,11,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step118776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118777⟩, step118778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118779⟩, True.intro⟩, True.intro⟩, step118780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71866 : Forces 14 118 12 [1,6,0,0,4,0,10,11,8,9,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step71867 : Forces 14 118 12 [1,6,0,0,4,0,10,0,8,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38008 : Forces 14 118 11 [1,6,0,0,4,0,10,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step71862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71863⟩, step71864⟩, True.intro⟩, step71865⟩, True.intro⟩, step71866⟩, True.intro⟩, True.intro⟩, step71867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38009 : Forces 14 118 11 [1,6,0,0,4,0,0,10,8,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38010 : Forces 14 118 11 [1,6,0,0,4,0,0,0,8,9,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step20425 : Forces 14 118 10 [1,6,0,0,4,0,0,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step38004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38005⟩, step38006⟩, True.intro⟩, step38007⟩, step38008⟩, step38009⟩, True.intro⟩, True.intro⟩, step38010⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
