import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38011 : Forces 14 118 11 [1,6,0,0,4,0,0,0,8,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step38012 : Forces 14 118 11 [1,6,10,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a9255344831468a41852082902),(769,p 0x52944d13463142908),(770,p 0x529444f3463142908),(1538,p 0xa52889e318c)] ?_
  decide +kernel

theorem step38013 : Forces 14 118 11 [1,6,0,10,4,0,0,0,8,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step38014 : Forces 14 118 11 [1,6,0,0,4,10,0,0,8,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step71868 : Forces 14 118 12 [1,6,0,0,4,0,10,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step153200 : Forces 14 118 14 [1,6,11,0,4,0,10,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step153201 : Forces 14 118 14 [1,6,11,13,4,0,10,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step153202 : Forces 14 118 14 [1,6,11,0,4,13,10,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step178745 : Forces 14 118 16 [1,6,11,0,4,0,10,13,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step178746 : Forces 14 118 16 [1,6,11,15,4,0,10,13,8,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cd52452904483143188),(2,p 0x294a1a318a)] ?_
  decide +kernel

theorem step178747 : Forces 14 118 16 [1,6,11,0,4,15,10,13,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step178748 : Forces 14 118 16 [1,6,11,0,4,0,10,13,8,15,9,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step169955 : Forces 14 118 15 [1,6,11,0,4,0,10,13,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178746⟩, True.intro⟩, step178747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153203 : Forces 14 118 14 [1,6,11,0,4,0,10,13,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169955
  decide +kernel

theorem step153204 : Forces 14 118 14 [1,6,11,0,4,0,10,0,8,13,9,3,2] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e44831468a41852082902),(1333,p 0x990838f1cc5162106),(1333,p 0x4210)] ?_
  decide +kernel

theorem step118781 : Forces 14 118 13 [1,6,11,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step153200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153201⟩, True.intro⟩, step153202⟩, True.intro⟩, step153203⟩, True.intro⟩, step153204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71869 : Forces 14 118 12 [1,6,11,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step118781
  decide +kernel

theorem step71870 : Forces 14 118 12 [1,6,0,11,4,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step71871 : Forces 14 118 12 [1,6,0,0,4,11,10,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step153205 : Forces 14 118 14 [1,6,0,0,4,0,10,11,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step153206 : Forces 14 118 14 [1,6,13,0,4,0,10,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step178749 : Forces 14 118 16 [1,6,0,13,4,0,10,11,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178750 : Forces 14 118 16 [1,6,15,13,4,0,10,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step178751 : Forces 14 118 16 [1,6,0,13,4,15,10,11,8,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step178752 : Forces 14 118 16 [1,6,0,13,4,0,10,11,8,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169956 : Forces 14 118 15 [1,6,0,13,4,0,10,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178750⟩, True.intro⟩, True.intro⟩, step178751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153207 : Forces 14 118 14 [1,6,0,13,4,0,10,11,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169956
  decide +kernel

theorem step178753 : Forces 14 118 16 [1,6,0,0,4,13,10,11,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step178754 : Forces 14 118 16 [1,6,15,0,4,13,10,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step178755 : Forces 14 118 16 [1,6,0,15,4,13,10,11,8,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178756 : Forces 14 118 16 [1,6,0,0,4,13,10,11,8,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169957 : Forces 14 118 15 [1,6,0,0,4,13,10,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178754⟩, step178755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153208 : Forces 14 118 14 [1,6,0,0,4,13,10,11,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169957
  decide +kernel

theorem step153209 : Forces 14 118 14 [1,6,0,0,4,0,10,11,8,13,9,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118782 : Forces 14 118 13 [1,6,0,0,4,0,10,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step153205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153206⟩, step153207⟩, True.intro⟩, step153208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71872 : Forces 14 118 12 [1,6,0,0,4,0,10,11,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step118782
  decide +kernel

theorem step71873 : Forces 14 118 12 [1,6,0,0,4,0,10,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38015 : Forces 14 118 11 [1,6,0,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step71868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71869⟩, step71870⟩, True.intro⟩, step71871⟩, True.intro⟩, step71872⟩, True.intro⟩, step71873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71874 : Forces 14 118 12 [1,6,0,0,4,0,0,10,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step71875 : Forces 14 118 12 [1,6,11,0,4,0,0,10,8,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step71876 : Forces 14 118 12 [1,6,0,11,4,0,0,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52943c631818c6)] ?_
  decide +kernel

theorem step71877 : Forces 14 118 12 [1,6,0,0,4,11,0,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step153210 : Forces 14 118 14 [1,6,0,0,4,0,11,10,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step153211 : Forces 14 118 14 [1,6,13,0,4,0,11,10,8,0,9,3,2] [] Required := by
  refine priced 9998 [(588,p 0xd9aa48d520528e4c931468a41852082902),(2353,p 0x52943463142908)] ?_
  decide +kernel

theorem step178757 : Forces 14 118 16 [1,6,0,13,4,0,11,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178758 : Forces 14 118 16 [1,6,15,13,4,0,11,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step178759 : Forces 14 118 16 [1,6,0,13,4,15,11,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step178760 : Forces 14 118 16 [1,6,0,13,4,0,11,10,8,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169958 : Forces 14 118 15 [1,6,0,13,4,0,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178758⟩, True.intro⟩, True.intro⟩, step178759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153212 : Forces 14 118 14 [1,6,0,13,4,0,11,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169958
  decide +kernel

theorem step178761 : Forces 14 118 16 [1,6,0,0,4,13,11,10,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step178762 : Forces 14 118 16 [1,6,15,0,4,13,11,10,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step178763 : Forces 14 118 16 [1,6,0,15,4,13,11,10,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step178764 : Forces 14 118 16 [1,6,0,0,4,13,11,10,8,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169959 : Forces 14 118 15 [1,6,0,0,4,13,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step178761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178762⟩, step178763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153213 : Forces 14 118 14 [1,6,0,0,4,13,11,10,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169959
  decide +kernel

theorem step153214 : Forces 14 118 14 [1,6,0,0,4,0,11,10,8,13,9,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118783 : Forces 14 118 13 [1,6,0,0,4,0,11,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step153210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153211⟩, step153212⟩, True.intro⟩, step153213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71878 : Forces 14 118 12 [1,6,0,0,4,0,11,10,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step118783
  decide +kernel

theorem step71879 : Forces 14 118 12 [1,6,0,0,4,0,0,10,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step38016 : Forces 14 118 11 [1,6,0,0,4,0,0,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step71874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71875⟩, step71876⟩, True.intro⟩, step71877⟩, step71878⟩, True.intro⟩, True.intro⟩, step71879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38017 : Forces 14 118 11 [1,6,0,0,4,0,0,0,8,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step20426 : Forces 14 118 10 [1,6,0,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step38011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38012⟩, step38013⟩, True.intro⟩, step38014⟩, step38015⟩, step38016⟩, True.intro⟩, step38017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20427 : Forces 14 118 10 [1,6,0,0,4,0,0,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step38018 : Forces 14 118 11 [1,6,9,0,4,0,0,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step38019 : Forces 14 118 11 [1,6,9,10,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step71880 : Forces 14 118 12 [1,6,9,0,4,10,0,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step71881 : Forces 14 118 12 [1,6,9,11,4,10,0,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step118784 : Forces 14 118 13 [1,6,9,0,4,10,11,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step118785 : Forces 14 118 13 [1,6,9,12,4,10,11,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step153215 : Forces 14 118 14 [1,6,9,0,4,10,11,12,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153216 : Forces 14 118 14 [1,6,9,13,4,10,11,12,0,8,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step153217 : Forces 14 118 14 [1,6,9,0,4,10,11,12,13,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step153218 : Forces 14 118 14 [1,6,9,0,4,10,11,12,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118786 : Forces 14 118 13 [1,6,9,0,4,10,11,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153217⟩, True.intro⟩, step153218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153219 : Forces 14 118 14 [1,6,9,0,4,10,11,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153220 : Forces 14 118 14 [1,6,9,13,4,10,11,0,12,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step153221 : Forces 14 118 14 [1,6,9,0,4,10,11,13,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step153222 : Forces 14 118 14 [1,6,9,0,4,10,11,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118787 : Forces 14 118 13 [1,6,9,0,4,10,11,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153221⟩, True.intro⟩, True.intro⟩, step153222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118788 : Forces 14 118 13 [1,6,9,0,4,10,11,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71882 : Forces 14 118 12 [1,6,9,0,4,10,11,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118786⟩, step118787⟩, True.intro⟩, step118788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118789 : Forces 14 118 13 [1,6,9,0,4,10,0,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118790 : Forces 14 118 13 [1,6,9,12,4,10,0,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153223 : Forces 14 118 14 [1,6,9,0,4,10,12,11,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153224 : Forces 14 118 14 [1,6,9,13,4,10,12,11,0,8,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step185934 : Forces 14 118 18 [1,6,9,0,4,10,12,11,13,8,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185935 : Forces 14 118 18 [1,6,9,17,4,10,12,11,13,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185936 : Forces 14 118 18 [1,6,9,0,4,10,12,11,13,8,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183887 : Forces 14 118 17 [1,6,9,0,4,10,12,11,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step185934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178765 : Forces 14 118 16 [1,6,9,0,4,10,12,11,13,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183887
  decide +kernel

theorem step169960 : Forces 14 118 15 [1,6,9,0,4,10,12,11,13,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178765
  decide +kernel

theorem step153225 : Forces 14 118 14 [1,6,9,0,4,10,12,11,13,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169960
  decide +kernel

theorem step153226 : Forces 14 118 14 [1,6,9,0,4,10,12,11,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118791 : Forces 14 118 13 [1,6,9,0,4,10,12,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153225⟩, True.intro⟩, step153226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153227 : Forces 14 118 14 [1,6,9,0,4,10,0,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153228 : Forces 14 118 14 [1,6,9,13,4,10,0,11,12,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153229 : Forces 14 118 14 [1,6,9,0,4,10,13,11,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153230 : Forces 14 118 14 [1,6,9,0,4,10,0,11,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118792 : Forces 14 118 13 [1,6,9,0,4,10,0,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153228⟩, True.intro⟩, True.intro⟩, step153229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118793 : Forces 14 118 13 [1,6,9,0,4,10,0,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71883 : Forces 14 118 12 [1,6,9,0,4,10,0,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118790⟩, True.intro⟩, True.intro⟩, step118791⟩, True.intro⟩, step118792⟩, True.intro⟩, step118793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118794 : Forces 14 118 13 [1,6,9,0,4,10,0,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step118795 : Forces 14 118 13 [1,6,9,12,4,10,0,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153231 : Forces 14 118 14 [1,6,9,0,4,10,12,0,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153232 : Forces 14 118 14 [1,6,9,13,4,10,12,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step185937 : Forces 14 118 18 [1,6,9,0,4,10,12,13,11,8,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185938 : Forces 14 118 18 [1,6,9,17,4,10,12,13,11,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step185939 : Forces 14 118 18 [1,6,9,0,4,10,12,13,11,8,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183888 : Forces 14 118 17 [1,6,9,0,4,10,12,13,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step185937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178766 : Forces 14 118 16 [1,6,9,0,4,10,12,13,11,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183888
  decide +kernel

theorem step169961 : Forces 14 118 15 [1,6,9,0,4,10,12,13,11,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178766
  decide +kernel

theorem step153233 : Forces 14 118 14 [1,6,9,0,4,10,12,13,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169961
  decide +kernel

theorem step153234 : Forces 14 118 14 [1,6,9,0,4,10,12,0,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118796 : Forces 14 118 13 [1,6,9,0,4,10,12,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step153231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153233⟩, True.intro⟩, True.intro⟩, step153234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153235 : Forces 14 118 14 [1,6,9,0,4,10,0,12,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153236 : Forces 14 118 14 [1,6,9,13,4,10,0,12,11,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153237 : Forces 14 118 14 [1,6,9,0,4,10,13,12,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153238 : Forces 14 118 14 [1,6,9,0,4,10,0,12,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118797 : Forces 14 118 13 [1,6,9,0,4,10,0,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step153235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153236⟩, True.intro⟩, True.intro⟩, step153237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118798 : Forces 14 118 13 [1,6,9,0,4,10,0,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71884 : Forces 14 118 12 [1,6,9,0,4,10,0,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step118794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118795⟩, True.intro⟩, True.intro⟩, step118796⟩, step118797⟩, True.intro⟩, True.intro⟩, step118798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71885 : Forces 14 118 12 [1,6,9,0,4,10,0,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38020 : Forces 14 118 11 [1,6,9,0,4,10,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71881⟩, True.intro⟩, True.intro⟩, step71882⟩, step71883⟩, step71884⟩, True.intro⟩, step71885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71886 : Forces 14 118 12 [1,6,9,0,4,0,10,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step71887 : Forces 14 118 12 [1,6,9,11,4,0,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71888 : Forces 14 118 12 [1,6,9,0,4,11,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118799 : Forces 14 118 13 [1,6,9,0,4,0,10,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118800 : Forces 14 118 13 [1,6,9,12,4,0,10,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step118801 : Forces 14 118 13 [1,6,9,0,4,12,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153239 : Forces 14 118 14 [1,6,9,0,4,0,10,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153240 : Forces 14 118 14 [1,6,9,13,4,0,10,11,12,8,0,3,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step153241 : Forces 14 118 14 [1,6,9,0,4,13,10,11,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153242 : Forces 14 118 14 [1,6,9,0,4,0,10,11,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118802 : Forces 14 118 13 [1,6,9,0,4,0,10,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153240⟩, True.intro⟩, step153241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118803 : Forces 14 118 13 [1,6,9,0,4,0,10,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71889 : Forces 14 118 12 [1,6,9,0,4,0,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118800⟩, True.intro⟩, step118801⟩, True.intro⟩, True.intro⟩, step118802⟩, True.intro⟩, step118803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118804 : Forces 14 118 13 [1,6,9,0,4,0,10,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118805 : Forces 14 118 13 [1,6,9,12,4,0,10,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118806 : Forces 14 118 13 [1,6,9,0,4,12,10,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153243 : Forces 14 118 14 [1,6,9,0,4,0,10,12,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153244 : Forces 14 118 14 [1,6,9,13,4,0,10,12,11,8,0,3,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step153245 : Forces 14 118 14 [1,6,9,0,4,13,10,12,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153246 : Forces 14 118 14 [1,6,9,0,4,0,10,12,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118807 : Forces 14 118 13 [1,6,9,0,4,0,10,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step153243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153244⟩, True.intro⟩, step153245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118808 : Forces 14 118 13 [1,6,9,0,4,0,10,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71890 : Forces 14 118 12 [1,6,9,0,4,0,10,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step118804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118805⟩, True.intro⟩, step118806⟩, True.intro⟩, step118807⟩, True.intro⟩, True.intro⟩, step118808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71891 : Forces 14 118 12 [1,6,9,0,4,0,10,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38021 : Forces 14 118 11 [1,6,9,0,4,0,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71887⟩, True.intro⟩, step71888⟩, True.intro⟩, step71889⟩, step71890⟩, True.intro⟩, step71891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71892 : Forces 14 118 12 [1,6,9,0,4,0,0,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step71893 : Forces 14 118 12 [1,6,9,11,4,0,0,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71894 : Forces 14 118 12 [1,6,9,0,4,11,0,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118809 : Forces 14 118 13 [1,6,9,0,4,0,11,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118810 : Forces 14 118 13 [1,6,9,12,4,0,11,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step118811 : Forces 14 118 13 [1,6,9,0,4,12,11,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153247 : Forces 14 118 14 [1,6,9,0,4,0,11,10,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153248 : Forces 14 118 14 [1,6,9,13,4,0,11,10,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step169962 : Forces 14 118 15 [1,6,9,0,4,13,11,10,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169963 : Forces 14 118 15 [1,6,9,14,4,13,11,10,12,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step169964 : Forces 14 118 15 [1,6,9,0,4,13,11,10,12,8,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step153249 : Forces 14 118 14 [1,6,9,0,4,13,11,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step169962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153250 : Forces 14 118 14 [1,6,9,0,4,0,11,10,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118812 : Forces 14 118 13 [1,6,9,0,4,0,11,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153248⟩, True.intro⟩, step153249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118813 : Forces 14 118 13 [1,6,9,0,4,0,11,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71895 : Forces 14 118 12 [1,6,9,0,4,0,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118810⟩, True.intro⟩, step118811⟩, True.intro⟩, True.intro⟩, step118812⟩, True.intro⟩, step118813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118814 : Forces 14 118 13 [1,6,9,0,4,0,0,10,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118815 : Forces 14 118 13 [1,6,9,12,4,0,0,10,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step118816 : Forces 14 118 13 [1,6,9,0,4,12,0,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153251 : Forces 14 118 14 [1,6,9,0,4,0,12,10,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153252 : Forces 14 118 14 [1,6,9,13,4,0,12,10,11,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153253 : Forces 14 118 14 [1,6,9,0,4,13,12,10,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step153254 : Forces 14 118 14 [1,6,9,0,4,0,12,10,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118817 : Forces 14 118 13 [1,6,9,0,4,0,12,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step153251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153252⟩, True.intro⟩, step153253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118818 : Forces 14 118 13 [1,6,9,0,4,0,0,10,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71896 : Forces 14 118 12 [1,6,9,0,4,0,0,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step118814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118815⟩, True.intro⟩, step118816⟩, step118817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71897 : Forces 14 118 12 [1,6,9,0,4,0,0,10,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38022 : Forces 14 118 11 [1,6,9,0,4,0,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71893⟩, True.intro⟩, step71894⟩, step71895⟩, True.intro⟩, step71896⟩, True.intro⟩, step71897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71898 : Forces 14 118 12 [1,6,9,0,4,0,0,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step71899 : Forces 14 118 12 [1,6,9,11,4,0,0,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71900 : Forces 14 118 12 [1,6,9,0,4,11,0,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118819 : Forces 14 118 13 [1,6,9,0,4,0,11,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118820 : Forces 14 118 13 [1,6,9,12,4,0,11,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118821 : Forces 14 118 13 [1,6,9,0,4,12,11,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153255 : Forces 14 118 14 [1,6,9,0,4,0,11,12,10,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153256 : Forces 14 118 14 [1,6,9,13,4,0,11,12,10,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step169965 : Forces 14 118 15 [1,6,9,0,4,13,11,12,10,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169966 : Forces 14 118 15 [1,6,9,14,4,13,11,12,10,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169967 : Forces 14 118 15 [1,6,9,0,4,13,11,12,10,8,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step153257 : Forces 14 118 14 [1,6,9,0,4,13,11,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step169965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153258 : Forces 14 118 14 [1,6,9,0,4,0,11,12,10,8,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step118822 : Forces 14 118 13 [1,6,9,0,4,0,11,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step153255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153256⟩, True.intro⟩, step153257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118823 : Forces 14 118 13 [1,6,9,0,4,0,11,0,10,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71901 : Forces 14 118 12 [1,6,9,0,4,0,11,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step118819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118820⟩, True.intro⟩, step118821⟩, True.intro⟩, step118822⟩, True.intro⟩, True.intro⟩, step118823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118824 : Forces 14 118 13 [1,6,9,0,4,0,0,11,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118825 : Forces 14 118 13 [1,6,9,12,4,0,0,11,10,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step118826 : Forces 14 118 13 [1,6,9,0,4,12,0,11,10,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153259 : Forces 14 118 14 [1,6,9,0,4,0,12,11,10,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153260 : Forces 14 118 14 [1,6,9,13,4,0,12,11,10,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153261 : Forces 14 118 14 [1,6,9,0,4,13,12,11,10,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step153262 : Forces 14 118 14 [1,6,9,0,4,0,12,11,10,8,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step118827 : Forces 14 118 13 [1,6,9,0,4,0,12,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step153259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153260⟩, True.intro⟩, step153261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118828 : Forces 14 118 13 [1,6,9,0,4,0,0,11,10,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71902 : Forces 14 118 12 [1,6,9,0,4,0,0,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step118824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118825⟩, True.intro⟩, step118826⟩, step118827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71903 : Forces 14 118 12 [1,6,9,0,4,0,0,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38023 : Forces 14 118 11 [1,6,9,0,4,0,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step71898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71899⟩, True.intro⟩, step71900⟩, step71901⟩, step71902⟩, True.intro⟩, True.intro⟩, step71903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38024 : Forces 14 118 11 [1,6,9,0,4,0,0,0,0,8,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20428 : Forces 14 118 10 [1,6,9,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38019⟩, True.intro⟩, step38020⟩, step38021⟩, step38022⟩, step38023⟩, True.intro⟩, step38024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20429 : Forces 14 118 10 [1,6,0,9,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2),(111,p 0xd5ac89e318c)] ?_
  decide +kernel

end Pure14L118
