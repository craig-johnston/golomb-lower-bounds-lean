import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17248 : Forces 14 118 10 [1,3,0,0,0,0,0,0,7,0,5,6,2] [9] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step17249 : Forces 14 118 10 [1,3,9,0,0,0,0,0,7,0,5,6,2] [] Required := by
  refine collision 0 3 10 13 13 ?_
  decide +kernel

theorem step17250 : Forces 14 118 10 [1,3,0,9,0,0,0,0,7,0,5,6,2] [] Required := by
  refine priced 10002 [(476,p 0x6cd524aa689e31482c518828c2),(953,p 0x6cb5249a679a294824418820c2),(3333,p 0x2279a294a)] ?_
  decide +kernel

theorem step31462 : Forces 14 118 11 [1,3,0,0,9,0,0,0,7,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step31463 : Forces 14 118 11 [1,3,10,0,9,0,0,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31464 : Forces 14 118 11 [1,3,0,10,9,0,0,0,7,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x366a925d34c831439882c518828c2),(1,p 0x113c631818c6)] ?_
  decide +kernel

theorem step31465 : Forces 14 118 11 [1,3,0,0,9,10,0,0,7,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x1729492678e730b1c318818c2),(3334,p 0x44739c2108)] ?_
  decide +kernel

theorem step98774 : Forces 14 118 13 [1,3,0,0,9,0,10,0,7,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step98775 : Forces 14 118 13 [1,3,12,0,9,0,10,0,7,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x2d4a26420e3c63142108),(1,p 0x2d4a1084063182108),(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step98776 : Forces 14 118 13 [1,3,0,12,9,0,10,0,7,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731431882c518828c2),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step165133 : Forces 14 118 15 [1,3,0,0,9,12,10,0,7,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step165134 : Forces 14 118 15 [1,3,14,0,9,12,10,0,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step175782 : Forces 14 118 16 [1,3,0,14,9,12,10,0,7,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175783 : Forces 14 118 16 [1,3,15,14,9,12,10,0,7,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c)] ?_
  decide +kernel

theorem step175784 : Forces 14 118 16 [1,3,0,14,9,12,10,15,7,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step175785 : Forces 14 118 16 [1,3,0,14,9,12,10,0,7,15,5,6,2] [] Required := by
  refine collision 3 6 8 13 35 ?_
  decide +kernel

theorem step165135 : Forces 14 118 15 [1,3,0,14,9,12,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step175782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175784⟩, True.intro⟩, step175785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165136 : Forces 14 118 15 [1,3,0,0,9,12,10,14,7,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step165137 : Forces 14 118 15 [1,3,0,0,9,12,10,0,7,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step139784 : Forces 14 118 14 [1,3,0,0,9,12,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step165133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165134⟩, step165135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165136⟩, True.intro⟩, step165137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98777 : Forces 14 118 13 [1,3,0,0,9,12,10,0,7,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139784
  decide +kernel

theorem step165138 : Forces 14 118 15 [1,3,0,0,9,0,10,12,7,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step165139 : Forces 14 118 15 [1,3,14,0,9,0,10,12,7,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142108),(1,p 0x16a5063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step175786 : Forces 14 118 16 [1,3,0,14,9,0,10,12,7,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175787 : Forces 14 118 16 [1,3,15,14,9,0,10,12,7,0,5,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181986 : Forces 14 118 17 [1,3,0,14,9,15,10,12,7,0,5,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181987 : Forces 14 118 17 [1,3,16,14,9,15,10,12,7,0,5,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181988 : Forces 14 118 17 [1,3,0,14,9,15,10,12,7,16,5,6,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step175788 : Forces 14 118 16 [1,3,0,14,9,15,10,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step181986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175789 : Forces 14 118 16 [1,3,0,14,9,0,10,12,7,15,5,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step165140 : Forces 14 118 15 [1,3,0,14,9,0,10,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step175786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175787⟩, True.intro⟩, True.intro⟩, step175788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165141 : Forces 14 118 15 [1,3,0,0,9,14,10,12,7,0,5,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step165142 : Forces 14 118 15 [1,3,0,0,9,0,10,12,7,14,5,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139785 : Forces 14 118 14 [1,3,0,0,9,0,10,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step165138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165139⟩, step165140⟩, True.intro⟩, step165141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98778 : Forces 14 118 13 [1,3,0,0,9,0,10,12,7,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139785
  decide +kernel

theorem step98779 : Forces 14 118 13 [1,3,0,0,9,0,10,0,7,12,5,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57706 : Forces 14 118 12 [1,3,0,0,9,0,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step98774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98775⟩, step98776⟩, True.intro⟩, step98777⟩, True.intro⟩, step98778⟩, True.intro⟩, step98779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31466 : Forces 14 118 11 [1,3,0,0,9,0,10,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57706
  decide +kernel

theorem step31467 : Forces 14 118 11 [1,3,0,0,9,0,0,10,7,0,5,6,2] [] Required := by
  refine priced 10000 [(476,p 0x366a922d482688e628d2c518828c2),(1429,p 0x1729492278c628b1c318818c2),(476,p 0x2d4a2268c628b1c318818c2),(1905,p 0x3c63182108)] ?_
  decide +kernel

theorem step31468 : Forces 14 118 11 [1,3,0,0,9,0,0,0,7,10,5,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step17251 : Forces 14 118 10 [1,3,0,0,9,0,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step31462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31463⟩, step31464⟩, True.intro⟩, step31465⟩, step31466⟩, step31467⟩, True.intro⟩, step31468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17252 : Forces 14 118 10 [1,3,0,0,0,9,0,0,7,0,5,6,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd524aa641cc3cd24418820c2),(834,p 0x5ca52499e39cc34b1c318818c2),(2500,p 0x44739c59218c6),(833,p 0x111ce7162108)] ?_
  decide +kernel

theorem step31469 : Forces 14 118 11 [1,3,0,0,0,0,9,0,7,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step31470 : Forces 14 118 11 [1,3,10,0,0,0,9,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31471 : Forces 14 118 11 [1,3,0,10,0,0,9,0,7,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x366a9254941c89e31482c518828c2),(2,p 0x365a924c941c89e314824418820c2),(2,p 0x365a924c941c79a294824418820c2),(9,p 0x21081a294a)] ?_
  decide +kernel

theorem step98780 : Forces 14 118 13 [1,3,0,0,10,0,9,0,7,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step98781 : Forces 14 118 13 [1,3,12,0,10,0,9,0,7,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x2d4a26420e3c63142108),(1,p 0x2d4a1084063182108),(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step98782 : Forces 14 118 13 [1,3,0,12,10,0,9,0,7,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731431882c518828c2),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step165143 : Forces 14 118 15 [1,3,0,0,10,12,9,0,7,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step165144 : Forces 14 118 15 [1,3,14,0,10,12,9,0,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step175790 : Forces 14 118 16 [1,3,0,14,10,12,9,0,7,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175791 : Forces 14 118 16 [1,3,15,14,10,12,9,0,7,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c)] ?_
  decide +kernel

theorem step175792 : Forces 14 118 16 [1,3,0,14,10,12,9,15,7,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step175793 : Forces 14 118 16 [1,3,0,14,10,12,9,0,7,15,5,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step165145 : Forces 14 118 15 [1,3,0,14,10,12,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step175790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175792⟩, True.intro⟩, step175793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165146 : Forces 14 118 15 [1,3,0,0,10,12,9,14,7,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step165147 : Forces 14 118 15 [1,3,0,0,10,12,9,0,7,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step139786 : Forces 14 118 14 [1,3,0,0,10,12,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step165143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165144⟩, step165145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165146⟩, True.intro⟩, step165147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98783 : Forces 14 118 13 [1,3,0,0,10,12,9,0,7,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139786
  decide +kernel

theorem step165148 : Forces 14 118 15 [1,3,0,0,10,0,9,12,7,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step165149 : Forces 14 118 15 [1,3,14,0,10,0,9,12,7,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142108),(1,p 0x16a5063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step175794 : Forces 14 118 16 [1,3,0,14,10,0,9,12,7,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175795 : Forces 14 118 16 [1,3,15,14,10,0,9,12,7,0,5,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175796 : Forces 14 118 16 [1,3,0,14,10,15,9,12,7,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step175797 : Forces 14 118 16 [1,3,0,14,10,0,9,12,7,15,5,6,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step165150 : Forces 14 118 15 [1,3,0,14,10,0,9,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step175794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175795⟩, True.intro⟩, True.intro⟩, step175796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165151 : Forces 14 118 15 [1,3,0,0,10,14,9,12,7,0,5,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step165152 : Forces 14 118 15 [1,3,0,0,10,0,9,12,7,14,5,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139787 : Forces 14 118 14 [1,3,0,0,10,0,9,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step165148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165149⟩, step165150⟩, True.intro⟩, step165151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98784 : Forces 14 118 13 [1,3,0,0,10,0,9,12,7,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139787
  decide +kernel

theorem step98785 : Forces 14 118 13 [1,3,0,0,10,0,9,0,7,12,5,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57707 : Forces 14 118 12 [1,3,0,0,10,0,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step98780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98781⟩, step98782⟩, True.intro⟩, step98783⟩, True.intro⟩, step98784⟩, True.intro⟩, step98785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31472 : Forces 14 118 11 [1,3,0,0,10,0,9,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57707
  decide +kernel

theorem step31473 : Forces 14 118 11 [1,3,0,0,0,10,9,0,7,0,5,6,2] [] Required := by
  refine priced 10000 [(952,p 0x3662924c941c420c3cd24418820c2),(953,p 0x17294926420e34b1c318818c2),(476,p 0xa52842102c91c318818c2),(1905,p 0x2108162108)] ?_
  decide +kernel

theorem step31474 : Forces 14 118 11 [1,3,0,0,0,0,9,10,7,0,5,6,2] [] Required := by
  refine priced 10005 [(556,p 0x366a92314816a39344f2c518828c2),(1111,p 0x16a50f2cb1c318818c2),(555,p 0x14a50f2c91c318818c2),(1667,p 0x6962108)] ?_
  decide +kernel

theorem step31475 : Forces 14 118 11 [1,3,0,0,0,0,9,0,7,10,5,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step17253 : Forces 14 118 10 [1,3,0,0,0,0,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step31469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31470⟩, step31471⟩, step31472⟩, step31473⟩, True.intro⟩, step31474⟩, True.intro⟩, step31475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17254 : Forces 14 118 10 [1,3,0,0,0,0,0,9,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xa52879a59218c6)] ?_
  decide +kernel

theorem step17255 : Forces 14 118 10 [1,3,0,0,0,0,0,0,7,9,5,6,2] [] Required := by
  refine priced 58 [(4,p 0x1755344f34518828c2),(2,p 0x154d13cd24418820c2),(2,p 0x1344f3491c318818c2)] ?_
  decide +kernel

theorem step8360 : Forces 14 118 9 [1,3,0,0,0,0,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step17248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17249⟩, step17250⟩, step17251⟩, step17252⟩, step17253⟩, step17254⟩, True.intro⟩, step17255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3469 : Forces 14 118 8 [1,3,0,0,0,0,0,0,7,0,5,6,2] [] Required := by
  refine advance 11 13 ?_ step8360
  decide +kernel

theorem step3470 : Forces 14 118 8 [1,3,0,0,0,0,0,0,0,7,5,6,2] [] Required := by
  refine priced 10000 [(189,p 0x6db5d344f34518828c2),(188,p 0x6d755344f34518828c2),(189,p 0x6d755144f2c518828c2),(1132,p 0x55344f34b24318818c2),(566,p 0x111ce7162108)] ?_
  decide +kernel

theorem step1530 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,0,0,5,2] [6] Required := by
  refine priced 58 [(4,p 0x6db6d755344f34518828c2),(2,p 0x6db5554d13cd24418820c2),(2,p 0x6d54d344f3491c318818c2)] ?_
  decide +kernel

theorem step1531 : Forces 14 118 7 [1,3,6,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(417,p 0x36db6aa68a268a41852082902),(416,p 0x36daaaa689e58a41842082102),(834,p 0xdaaaa689e6922106),(416,p 0x36aa689e69a2108),(1667,p 0xaa689e6962108)] ?_
  decide +kernel

theorem step8361 : Forces 14 118 9 [1,3,0,6,0,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa9a2394834518828c2),(2,p 0x36daaaa689e314824418820c2),(2,p 0xdaa9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step8362 : Forces 14 118 9 [1,3,8,6,0,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(326,p 0x1b6db55344f1ca40c51862883142),(544,p 0x36baa9a279a2948),(652,p 0x36aaa9a279a2948),(543,p 0x36aaa9a27962948),(109,p 0x2eaaa9a26962948),(652,p 0xbaa9a689a294a),(544,p 0xbaa9a279a294a)] ?_
  decide +kernel

theorem step17256 : Forces 14 118 10 [1,3,0,6,8,0,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c8314398834518828c2),(2,p 0x1b6d5553447314318824418820c2),(2,p 0xdaa9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step17257 : Forces 14 118 10 [1,3,9,6,8,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36db6baa99062873103186),(2,p 0x1b6d55534473143188),(2,p 0xdaa9a689e318a)] ?_
  decide +kernel

theorem step17258 : Forces 14 118 10 [1,3,0,6,8,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0xdb6daea92730839441c834618830c2),(417,p 0xdaa9a239ce),(417,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step31476 : Forces 14 118 11 [1,3,0,6,8,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31477 : Forces 14 118 11 [1,3,10,6,8,0,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step31478 : Forces 14 118 11 [1,3,0,6,8,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db6d5250712830841442082c518828c2)] ?_
  decide +kernel

theorem step57708 : Forces 14 118 12 [1,3,0,6,8,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step57709 : Forces 14 118 12 [1,3,11,6,8,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step57710 : Forces 14 118 12 [1,3,0,6,8,11,9,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step98786 : Forces 14 118 13 [1,3,0,6,8,0,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step98787 : Forces 14 118 13 [1,3,12,6,8,0,9,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step98788 : Forces 14 118 13 [1,3,0,6,8,12,9,10,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step98789 : Forces 14 118 13 [1,3,0,6,8,0,9,10,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step98790 : Forces 14 118 13 [1,3,0,6,8,0,9,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57711 : Forces 14 118 12 [1,3,0,6,8,0,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step98786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98787⟩, True.intro⟩, True.intro⟩, step98788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98789⟩, step98790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57712 : Forces 14 118 12 [1,3,0,6,8,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step98791 : Forces 14 118 13 [1,3,0,6,8,0,9,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98792 : Forces 14 118 13 [1,3,12,6,8,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step139788 : Forces 14 118 14 [1,3,0,6,8,12,9,10,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step139789 : Forces 14 118 14 [1,3,13,6,8,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step175798 : Forces 14 118 16 [1,3,0,6,8,12,9,10,13,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175799 : Forces 14 118 16 [1,3,15,6,8,12,9,10,13,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step175800 : Forces 14 118 16 [1,3,0,6,8,12,9,10,13,15,11,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step165153 : Forces 14 118 15 [1,3,0,6,8,12,9,10,13,0,11,5,2] [] Required := by
  refine splitGap ?_ step175798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139790 : Forces 14 118 14 [1,3,0,6,8,12,9,10,13,0,11,5,2] [] Required := by
  refine advance 3 5 ?_ step165153
  decide +kernel

theorem step139791 : Forces 14 118 14 [1,3,0,6,8,12,9,10,0,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step98793 : Forces 14 118 13 [1,3,0,6,8,12,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step139788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139790⟩, step139791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139792 : Forces 14 118 14 [1,3,0,6,8,0,9,10,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139793 : Forces 14 118 14 [1,3,13,6,8,0,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139794 : Forces 14 118 14 [1,3,0,6,8,13,9,10,12,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step139795 : Forces 14 118 14 [1,3,0,6,8,0,9,10,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98794 : Forces 14 118 13 [1,3,0,6,8,0,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step139792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139793⟩, True.intro⟩, True.intro⟩, step139794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139796 : Forces 14 118 14 [1,3,0,6,8,0,9,10,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139797 : Forces 14 118 14 [1,3,13,6,8,0,9,10,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139798 : Forces 14 118 14 [1,3,0,6,8,13,9,10,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step139799 : Forces 14 118 14 [1,3,0,6,8,0,9,10,13,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step98795 : Forces 14 118 13 [1,3,0,6,8,0,9,10,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step139796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139797⟩, True.intro⟩, True.intro⟩, step139798⟩, True.intro⟩, True.intro⟩, step139799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57713 : Forces 14 118 12 [1,3,0,6,8,0,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step98791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98792⟩, True.intro⟩, True.intro⟩, step98793⟩, True.intro⟩, True.intro⟩, step98794⟩, step98795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31479 : Forces 14 118 11 [1,3,0,6,8,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57709⟩, True.intro⟩, True.intro⟩, step57710⟩, True.intro⟩, True.intro⟩, step57711⟩, step57712⟩, step57713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57714 : Forces 14 118 12 [1,3,0,6,8,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57715 : Forces 14 118 12 [1,3,11,6,8,0,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step57716 : Forces 14 118 12 [1,3,0,6,8,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128308414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2),(526,p 0xb5ac4210)] ?_
  decide +kernel

theorem step98796 : Forces 14 118 13 [1,3,0,6,8,0,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step98797 : Forces 14 118 13 [1,3,12,6,8,0,9,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step98798 : Forces 14 118 13 [1,3,0,6,8,12,9,11,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step98799 : Forces 14 118 13 [1,3,0,6,8,0,9,11,10,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step139800 : Forces 14 118 14 [1,3,0,6,8,0,9,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139801 : Forces 14 118 14 [1,3,13,6,8,0,9,11,10,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step139802 : Forces 14 118 14 [1,3,0,6,8,13,9,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139803 : Forces 14 118 14 [1,3,0,6,8,0,9,11,10,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step98800 : Forces 14 118 13 [1,3,0,6,8,0,9,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step139800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139801⟩, True.intro⟩, True.intro⟩, step139802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57717 : Forces 14 118 12 [1,3,0,6,8,0,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98797⟩, True.intro⟩, True.intro⟩, step98798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98799⟩, step98800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57718 : Forces 14 118 12 [1,3,0,6,8,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step98801 : Forces 14 118 13 [1,3,0,6,8,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98802 : Forces 14 118 13 [1,3,12,6,8,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step98803 : Forces 14 118 13 [1,3,0,6,8,12,9,0,10,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step139804 : Forces 14 118 14 [1,3,0,6,8,0,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139805 : Forces 14 118 14 [1,3,13,6,8,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139806 : Forces 14 118 14 [1,3,0,6,8,13,9,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step139807 : Forces 14 118 14 [1,3,0,6,8,0,9,12,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98804 : Forces 14 118 13 [1,3,0,6,8,0,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step139804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139805⟩, True.intro⟩, True.intro⟩, step139806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98805 : Forces 14 118 13 [1,3,0,6,8,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step57719 : Forces 14 118 12 [1,3,0,6,8,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step98801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98802⟩, True.intro⟩, True.intro⟩, step98803⟩, True.intro⟩, step98804⟩, True.intro⟩, step98805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31480 : Forces 14 118 11 [1,3,0,6,8,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step57714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57715⟩, True.intro⟩, True.intro⟩, step57716⟩, True.intro⟩, step57717⟩, True.intro⟩, step57718⟩, step57719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31481 : Forces 14 118 11 [1,3,0,6,8,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x6cd5a8dae520e4c8314398834518828c2),(357,p 0x6cd5a8daa520e44831439882c518828c2),(357,p 0x6cd5a8baa4a0e44831439882c518828c2),(715,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step57720 : Forces 14 118 12 [1,3,0,6,8,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57721 : Forces 14 118 12 [1,3,11,6,8,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step57722 : Forces 14 118 12 [1,3,0,6,8,11,9,0,0,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0xdae9928388418420a2c518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step98806 : Forces 14 118 13 [1,3,0,6,8,0,9,11,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98807 : Forces 14 118 13 [1,3,12,6,8,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step98808 : Forces 14 118 13 [1,3,0,6,8,12,9,11,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step139808 : Forces 14 118 14 [1,3,0,6,8,0,9,11,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139809 : Forces 14 118 14 [1,3,13,6,8,0,9,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step181989 : Forces 14 118 17 [1,3,0,6,8,13,9,11,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181990 : Forces 14 118 17 [1,3,16,6,8,13,9,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step181991 : Forces 14 118 17 [1,3,0,6,8,13,9,11,12,16,10,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step175801 : Forces 14 118 16 [1,3,0,6,8,13,9,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step181989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165154 : Forces 14 118 15 [1,3,0,6,8,13,9,11,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175801
  decide +kernel

theorem step139810 : Forces 14 118 14 [1,3,0,6,8,13,9,11,12,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165154
  decide +kernel

theorem step139811 : Forces 14 118 14 [1,3,0,6,8,0,9,11,12,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step98809 : Forces 14 118 13 [1,3,0,6,8,0,9,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step139808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139809⟩, True.intro⟩, True.intro⟩, step139810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98810 : Forces 14 118 13 [1,3,0,6,8,0,9,11,0,12,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6ca4a04a4e44831439882c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step57723 : Forces 14 118 12 [1,3,0,6,8,0,9,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step98806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98807⟩, True.intro⟩, True.intro⟩, step98808⟩, True.intro⟩, True.intro⟩, step98809⟩, step98810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98811 : Forces 14 118 13 [1,3,0,6,8,0,9,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98812 : Forces 14 118 13 [1,3,12,6,8,0,9,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step98813 : Forces 14 118 13 [1,3,0,6,8,12,9,0,11,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc524a928388418420a2c518828c2),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step139812 : Forces 14 118 14 [1,3,0,6,8,0,9,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139813 : Forces 14 118 14 [1,3,13,6,8,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139814 : Forces 14 118 14 [1,3,0,6,8,13,9,12,11,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139815 : Forces 14 118 14 [1,3,0,6,8,0,9,12,11,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step98814 : Forces 14 118 13 [1,3,0,6,8,0,9,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step139812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139813⟩, True.intro⟩, True.intro⟩, step139814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98815 : Forces 14 118 13 [1,3,0,6,8,0,9,0,11,12,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731431882c518828c2),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step57724 : Forces 14 118 12 [1,3,0,6,8,0,9,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step98811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98812⟩, True.intro⟩, True.intro⟩, step98813⟩, True.intro⟩, step98814⟩, True.intro⟩, step98815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57725 : Forces 14 118 12 [1,3,0,6,8,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 9 [(1,p 0xdaa4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step31482 : Forces 14 118 11 [1,3,0,6,8,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step57720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57721⟩, True.intro⟩, True.intro⟩, step57722⟩, True.intro⟩, step57723⟩, step57724⟩, step57725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17259 : Forces 14 118 10 [1,3,0,6,8,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31477⟩, True.intro⟩, True.intro⟩, step31478⟩, True.intro⟩, step31479⟩, step31480⟩, step31481⟩, step31482⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
