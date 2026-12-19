import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75843 : Forces 13 101 10 [1,4,0,0,3,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step75844 : Forces 13 101 10 [1,4,9,0,3,7,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step75845 : Forces 13 101 10 [1,4,0,9,3,7,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(323,p 0x32cb2990730839441c834618830c2),(107,p 0x32cb2990730839439c834618830c2),(323,p 0x32caa990730839439c834618830c2),(107,p 0x32caa88e730739439c82c518828c2),(3118,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step212482 : Forces 13 101 12 [1,4,0,0,3,7,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step212483 : Forces 13 101 12 [1,4,11,0,3,7,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step305144 : Forces 13 101 13 [1,4,0,11,3,7,9,0,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step305145 : Forces 13 101 13 [1,4,12,11,3,7,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step305146 : Forces 13 101 13 [1,4,0,11,3,7,9,12,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step378141 : Forces 13 101 14 [1,4,0,11,3,7,9,0,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378142 : Forces 13 101 14 [1,4,13,11,3,7,9,0,12,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step378143 : Forces 13 101 14 [1,4,0,11,3,7,9,13,12,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step378144 : Forces 13 101 14 [1,4,0,11,3,7,9,0,12,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step305147 : Forces 13 101 13 [1,4,0,11,3,7,9,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step378141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378143⟩, True.intro⟩, step378144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305148 : Forces 13 101 13 [1,4,0,11,3,7,9,0,0,12,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step212484 : Forces 13 101 12 [1,4,0,11,3,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step305144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305146⟩, step305147⟩, step305148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305149 : Forces 13 101 13 [1,4,0,0,3,7,9,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step305150 : Forces 13 101 13 [1,4,12,0,3,7,9,11,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step378145 : Forces 13 101 14 [1,4,0,12,3,7,9,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step378146 : Forces 13 101 14 [1,4,13,12,3,7,9,11,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step418891 : Forces 13 101 15 [1,4,0,12,3,7,9,11,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418892 : Forces 13 101 15 [1,4,14,12,3,7,9,11,13,0,6,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step418893 : Forces 13 101 15 [1,4,0,12,3,7,9,11,13,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378147 : Forces 13 101 14 [1,4,0,12,3,7,9,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step418891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378148 : Forces 13 101 14 [1,4,0,12,3,7,9,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305151 : Forces 13 101 13 [1,4,0,12,3,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step378145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378147⟩, step378148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378149 : Forces 13 101 14 [1,4,0,0,3,7,9,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step418894 : Forces 13 101 15 [1,4,13,0,3,7,9,11,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418895 : Forces 13 101 15 [1,4,13,14,3,7,9,11,12,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step418896 : Forces 13 101 15 [1,4,13,0,3,7,9,11,12,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step378150 : Forces 13 101 14 [1,4,13,0,3,7,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step418894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378151 : Forces 13 101 14 [1,4,0,13,3,7,9,11,12,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378152 : Forces 13 101 14 [1,4,0,0,3,7,9,11,12,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305152 : Forces 13 101 13 [1,4,0,0,3,7,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step378149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378150⟩, step378151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305153 : Forces 13 101 13 [1,4,0,0,3,7,9,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212485 : Forces 13 101 12 [1,4,0,0,3,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step305149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305150⟩, step305151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305152⟩, step305153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305154 : Forces 13 101 13 [1,4,0,0,3,7,9,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step305155 : Forces 13 101 13 [1,4,12,0,3,7,9,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step378153 : Forces 13 101 14 [1,4,0,12,3,7,9,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378154 : Forces 13 101 14 [1,4,13,12,3,7,9,0,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step378155 : Forces 13 101 14 [1,4,0,12,3,7,9,13,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step378156 : Forces 13 101 14 [1,4,0,12,3,7,9,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305156 : Forces 13 101 13 [1,4,0,12,3,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step378153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378155⟩, True.intro⟩, step378156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378157 : Forces 13 101 14 [1,4,0,0,3,7,9,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step418897 : Forces 13 101 15 [1,4,13,0,3,7,9,12,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418898 : Forces 13 101 15 [1,4,13,14,3,7,9,12,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step418899 : Forces 13 101 15 [1,4,13,0,3,7,9,12,11,14,6,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step378158 : Forces 13 101 14 [1,4,13,0,3,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step418897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378159 : Forces 13 101 14 [1,4,0,13,3,7,9,12,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378160 : Forces 13 101 14 [1,4,0,0,3,7,9,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305157 : Forces 13 101 13 [1,4,0,0,3,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step378157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378158⟩, step378159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378161 : Forces 13 101 14 [1,4,0,0,3,7,9,0,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step378162 : Forces 13 101 14 [1,4,13,0,3,7,9,0,11,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step378163 : Forces 13 101 14 [1,4,0,13,3,7,9,0,11,12,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step378164 : Forces 13 101 14 [1,4,0,0,3,7,9,13,11,12,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step305158 : Forces 13 101 13 [1,4,0,0,3,7,9,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step378161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378162⟩, step378163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212486 : Forces 13 101 12 [1,4,0,0,3,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step305154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305155⟩, step305156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305157⟩, True.intro⟩, step305158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212487 : Forces 13 101 12 [1,4,0,0,3,7,9,0,0,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step135816 : Forces 13 101 11 [1,4,0,0,3,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step212482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212483⟩, step212484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212485⟩, step212486⟩, step212487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75846 : Forces 13 101 10 [1,4,0,0,3,7,9,0,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step135816
  decide +kernel

theorem step212488 : Forces 13 101 12 [1,4,0,0,3,7,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step305159 : Forces 13 101 13 [1,4,11,0,3,7,0,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step305160 : Forces 13 101 13 [1,4,11,12,3,7,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step378165 : Forces 13 101 14 [1,4,11,0,3,7,12,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step378166 : Forces 13 101 14 [1,4,11,13,3,7,12,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step378167 : Forces 13 101 14 [1,4,11,0,3,7,12,9,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step378168 : Forces 13 101 14 [1,4,11,0,3,7,12,9,0,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305161 : Forces 13 101 13 [1,4,11,0,3,7,12,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step378165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378167⟩, step378168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378169 : Forces 13 101 14 [1,4,11,0,3,7,0,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378170 : Forces 13 101 14 [1,4,11,13,3,7,0,9,12,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step418900 : Forces 13 101 15 [1,4,11,0,3,7,13,9,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418901 : Forces 13 101 15 [1,4,11,14,3,7,13,9,12,0,6,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step418902 : Forces 13 101 15 [1,4,11,0,3,7,13,9,12,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step378171 : Forces 13 101 14 [1,4,11,0,3,7,13,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step418900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378172 : Forces 13 101 14 [1,4,11,0,3,7,0,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305162 : Forces 13 101 13 [1,4,11,0,3,7,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step378169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378170⟩, True.intro⟩, True.intro⟩, step378171⟩, True.intro⟩, True.intro⟩, step378172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378173 : Forces 13 101 14 [1,4,11,0,3,7,0,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378174 : Forces 13 101 14 [1,4,11,13,3,7,0,9,0,12,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step378175 : Forces 13 101 14 [1,4,11,0,3,7,13,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step418903 : Forces 13 101 15 [1,4,11,0,3,7,0,9,13,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418904 : Forces 13 101 15 [1,4,11,14,3,7,0,9,13,12,6,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step418905 : Forces 13 101 15 [1,4,11,0,3,7,14,9,13,12,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step378176 : Forces 13 101 14 [1,4,11,0,3,7,0,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step418903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418904⟩, True.intro⟩, True.intro⟩, step418905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305163 : Forces 13 101 13 [1,4,11,0,3,7,0,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step378173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378174⟩, True.intro⟩, True.intro⟩, step378175⟩, True.intro⟩, step378176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212489 : Forces 13 101 12 [1,4,11,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step305159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305160⟩, True.intro⟩, True.intro⟩, step305161⟩, True.intro⟩, step305162⟩, step305163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305164 : Forces 13 101 13 [1,4,0,11,3,7,0,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step305165 : Forces 13 101 13 [1,4,12,11,3,7,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step305166 : Forces 13 101 13 [1,4,0,11,3,7,12,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step305167 : Forces 13 101 13 [1,4,0,11,3,7,0,9,12,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step378177 : Forces 13 101 14 [1,4,0,11,3,7,0,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step378178 : Forces 13 101 14 [1,4,13,11,3,7,0,9,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step378179 : Forces 13 101 14 [1,4,0,11,3,7,13,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step438740 : Forces 13 101 16 [1,4,0,11,3,7,0,9,13,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438741 : Forces 13 101 16 [1,4,15,11,3,7,0,9,13,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438742 : Forces 13 101 16 [1,4,0,11,3,7,15,9,13,12,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step418906 : Forces 13 101 15 [1,4,0,11,3,7,0,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step438740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378180 : Forces 13 101 14 [1,4,0,11,3,7,0,9,13,12,6,2] [] Required := by
  refine advance 3 5 ?_ step418906
  decide +kernel

theorem step305168 : Forces 13 101 13 [1,4,0,11,3,7,0,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step378177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378179⟩, True.intro⟩, step378180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212490 : Forces 13 101 12 [1,4,0,11,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step305164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305166⟩, True.intro⟩, step305167⟩, step305168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305169 : Forces 13 101 13 [1,4,0,0,3,7,11,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step378181 : Forces 13 101 14 [1,4,12,0,3,7,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step378182 : Forces 13 101 14 [1,4,12,13,3,7,11,9,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step418907 : Forces 13 101 15 [1,4,12,0,3,7,11,9,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418908 : Forces 13 101 15 [1,4,12,14,3,7,11,9,13,0,6,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step418909 : Forces 13 101 15 [1,4,12,0,3,7,11,9,13,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step378183 : Forces 13 101 14 [1,4,12,0,3,7,11,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step418907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378184 : Forces 13 101 14 [1,4,12,0,3,7,11,9,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step305170 : Forces 13 101 13 [1,4,12,0,3,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step378181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378183⟩, step378184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378185 : Forces 13 101 14 [1,4,0,12,3,7,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step378186 : Forces 13 101 14 [1,4,13,12,3,7,11,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step378187 : Forces 13 101 14 [1,4,0,12,3,7,11,9,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step378188 : Forces 13 101 14 [1,4,0,12,3,7,11,9,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step305171 : Forces 13 101 13 [1,4,0,12,3,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step378185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378187⟩, step378188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305172 : Forces 13 101 13 [1,4,0,0,3,7,11,9,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step305173 : Forces 13 101 13 [1,4,0,0,3,7,11,9,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212491 : Forces 13 101 12 [1,4,0,0,3,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step305169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305170⟩, step305171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305172⟩, step305173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305174 : Forces 13 101 13 [1,4,0,0,3,7,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step378189 : Forces 13 101 14 [1,4,12,0,3,7,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378190 : Forces 13 101 14 [1,4,12,13,3,7,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step378191 : Forces 13 101 14 [1,4,12,0,3,7,13,9,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step418910 : Forces 13 101 15 [1,4,12,0,3,7,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418911 : Forces 13 101 15 [1,4,12,14,3,7,0,9,11,13,6,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step418912 : Forces 13 101 15 [1,4,12,0,3,7,14,9,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step378192 : Forces 13 101 14 [1,4,12,0,3,7,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step418910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418911⟩, True.intro⟩, True.intro⟩, step418912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305175 : Forces 13 101 13 [1,4,12,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step378189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378190⟩, True.intro⟩, True.intro⟩, step378191⟩, True.intro⟩, True.intro⟩, step378192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378193 : Forces 13 101 14 [1,4,0,12,3,7,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378194 : Forces 13 101 14 [1,4,13,12,3,7,0,9,11,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step378195 : Forces 13 101 14 [1,4,0,12,3,7,13,9,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step418913 : Forces 13 101 15 [1,4,0,12,3,7,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418914 : Forces 13 101 15 [1,4,14,12,3,7,0,9,11,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step418915 : Forces 13 101 15 [1,4,0,12,3,7,14,9,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step378196 : Forces 13 101 14 [1,4,0,12,3,7,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step418913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305176 : Forces 13 101 13 [1,4,0,12,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step378193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378195⟩, True.intro⟩, True.intro⟩, step378196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378197 : Forces 13 101 14 [1,4,0,0,3,7,12,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step418916 : Forces 13 101 15 [1,4,13,0,3,7,12,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418917 : Forces 13 101 15 [1,4,13,14,3,7,12,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step418918 : Forces 13 101 15 [1,4,13,0,3,7,12,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378198 : Forces 13 101 14 [1,4,13,0,3,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step418916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418919 : Forces 13 101 15 [1,4,0,13,3,7,12,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418920 : Forces 13 101 15 [1,4,14,13,3,7,12,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step418921 : Forces 13 101 15 [1,4,0,13,3,7,12,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378199 : Forces 13 101 14 [1,4,0,13,3,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step418919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378200 : Forces 13 101 14 [1,4,0,0,3,7,12,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305177 : Forces 13 101 13 [1,4,0,0,3,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step378197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378198⟩, step378199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305178 : Forces 13 101 13 [1,4,0,0,3,7,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212492 : Forces 13 101 12 [1,4,0,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step305174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305175⟩, step305176⟩, True.intro⟩, True.intro⟩, step305177⟩, True.intro⟩, True.intro⟩, step305178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305179 : Forces 13 101 13 [1,4,0,0,3,7,0,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step305180 : Forces 13 101 13 [1,4,12,0,3,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step378201 : Forces 13 101 14 [1,4,0,12,3,7,0,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step378202 : Forces 13 101 14 [1,4,13,12,3,7,0,9,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378203 : Forces 13 101 14 [1,4,0,12,3,7,13,9,0,11,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step378204 : Forces 13 101 14 [1,4,0,12,3,7,0,9,13,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step305181 : Forces 13 101 13 [1,4,0,12,3,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step378201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378203⟩, True.intro⟩, step378204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305182 : Forces 13 101 13 [1,4,0,0,3,7,12,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step378205 : Forces 13 101 14 [1,4,0,0,3,7,0,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378206 : Forces 13 101 14 [1,4,13,0,3,7,0,9,12,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378207 : Forces 13 101 14 [1,4,0,13,3,7,0,9,12,11,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step378208 : Forces 13 101 14 [1,4,0,0,3,7,13,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step305183 : Forces 13 101 13 [1,4,0,0,3,7,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step378205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378206⟩, step378207⟩, True.intro⟩, True.intro⟩, step378208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212493 : Forces 13 101 12 [1,4,0,0,3,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step305179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305180⟩, step305181⟩, True.intro⟩, True.intro⟩, step305182⟩, True.intro⟩, step305183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135817 : Forces 13 101 11 [1,4,0,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step212488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212489⟩, step212490⟩, True.intro⟩, True.intro⟩, step212491⟩, True.intro⟩, step212492⟩, step212493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75847 : Forces 13 101 10 [1,4,0,0,3,7,0,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step135817
  decide +kernel

theorem step212494 : Forces 13 101 12 [1,4,0,0,3,7,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step305184 : Forces 13 101 13 [1,4,11,0,3,7,0,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step305185 : Forces 13 101 13 [1,4,11,12,3,7,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step378209 : Forces 13 101 14 [1,4,11,0,3,7,12,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378210 : Forces 13 101 14 [1,4,11,13,3,7,12,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step378211 : Forces 13 101 14 [1,4,11,0,3,7,12,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step378212 : Forces 13 101 14 [1,4,11,0,3,7,12,0,9,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step305186 : Forces 13 101 13 [1,4,11,0,3,7,12,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step378209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378211⟩, True.intro⟩, step378212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378213 : Forces 13 101 14 [1,4,11,0,3,7,0,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378214 : Forces 13 101 14 [1,4,11,13,3,7,0,12,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step418922 : Forces 13 101 15 [1,4,11,0,3,7,13,12,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418923 : Forces 13 101 15 [1,4,11,14,3,7,13,12,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step418924 : Forces 13 101 15 [1,4,11,0,3,7,13,12,9,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step378215 : Forces 13 101 14 [1,4,11,0,3,7,13,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step418922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378216 : Forces 13 101 14 [1,4,11,0,3,7,0,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305187 : Forces 13 101 13 [1,4,11,0,3,7,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step378213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378214⟩, True.intro⟩, True.intro⟩, step378215⟩, True.intro⟩, True.intro⟩, step378216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378217 : Forces 13 101 14 [1,4,11,0,3,7,0,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step378218 : Forces 13 101 14 [1,4,11,13,3,7,0,0,9,12,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step378219 : Forces 13 101 14 [1,4,11,0,3,7,13,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step418925 : Forces 13 101 15 [1,4,11,0,3,7,0,13,9,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418926 : Forces 13 101 15 [1,4,11,14,3,7,0,13,9,12,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step418927 : Forces 13 101 15 [1,4,11,0,3,7,14,13,9,12,6,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step378220 : Forces 13 101 14 [1,4,11,0,3,7,0,13,9,12,6,2] [] Required := by
  refine splitGap ?_ step418925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418926⟩, True.intro⟩, True.intro⟩, step418927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305188 : Forces 13 101 13 [1,4,11,0,3,7,0,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step378217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378218⟩, True.intro⟩, True.intro⟩, step378219⟩, step378220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212495 : Forces 13 101 12 [1,4,11,0,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305185⟩, True.intro⟩, True.intro⟩, step305186⟩, step305187⟩, True.intro⟩, step305188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305189 : Forces 13 101 13 [1,4,0,11,3,7,0,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step305190 : Forces 13 101 13 [1,4,12,11,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step378221 : Forces 13 101 14 [1,4,0,11,3,7,12,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378222 : Forces 13 101 14 [1,4,13,11,3,7,12,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step378223 : Forces 13 101 14 [1,4,0,11,3,7,12,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step378224 : Forces 13 101 14 [1,4,0,11,3,7,12,0,9,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step305191 : Forces 13 101 13 [1,4,0,11,3,7,12,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step378221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378223⟩, True.intro⟩, step378224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305192 : Forces 13 101 13 [1,4,0,11,3,7,0,12,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step305193 : Forces 13 101 13 [1,4,0,11,3,7,0,0,9,12,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step212496 : Forces 13 101 12 [1,4,0,11,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305191⟩, step305192⟩, True.intro⟩, step305193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305194 : Forces 13 101 13 [1,4,0,0,3,7,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step378225 : Forces 13 101 14 [1,4,12,0,3,7,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378226 : Forces 13 101 14 [1,4,12,13,3,7,11,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step418928 : Forces 13 101 15 [1,4,12,0,3,7,11,13,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418929 : Forces 13 101 15 [1,4,12,14,3,7,11,13,9,0,6,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step418930 : Forces 13 101 15 [1,4,12,0,3,7,11,13,9,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step378227 : Forces 13 101 14 [1,4,12,0,3,7,11,13,9,0,6,2] [] Required := by
  refine splitGap ?_ step418928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378228 : Forces 13 101 14 [1,4,12,0,3,7,11,0,9,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step305195 : Forces 13 101 13 [1,4,12,0,3,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step378225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378227⟩, True.intro⟩, step378228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378229 : Forces 13 101 14 [1,4,0,12,3,7,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378230 : Forces 13 101 14 [1,4,13,12,3,7,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step378231 : Forces 13 101 14 [1,4,0,12,3,7,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step378232 : Forces 13 101 14 [1,4,0,12,3,7,11,0,9,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step305196 : Forces 13 101 13 [1,4,0,12,3,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step378229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378231⟩, True.intro⟩, step378232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305197 : Forces 13 101 13 [1,4,0,0,3,7,11,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step305198 : Forces 13 101 13 [1,4,0,0,3,7,11,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step212497 : Forces 13 101 12 [1,4,0,0,3,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305195⟩, step305196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305197⟩, True.intro⟩, step305198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305199 : Forces 13 101 13 [1,4,0,0,3,7,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step378233 : Forces 13 101 14 [1,4,12,0,3,7,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378234 : Forces 13 101 14 [1,4,12,13,3,7,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step378235 : Forces 13 101 14 [1,4,12,0,3,7,13,11,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step418931 : Forces 13 101 15 [1,4,12,0,3,7,0,11,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418932 : Forces 13 101 15 [1,4,12,14,3,7,0,11,9,13,6,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step418933 : Forces 13 101 15 [1,4,12,0,3,7,14,11,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step378236 : Forces 13 101 14 [1,4,12,0,3,7,0,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step418931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418932⟩, True.intro⟩, True.intro⟩, step418933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305200 : Forces 13 101 13 [1,4,12,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step378233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378234⟩, True.intro⟩, True.intro⟩, step378235⟩, True.intro⟩, True.intro⟩, step378236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378237 : Forces 13 101 14 [1,4,0,12,3,7,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378238 : Forces 13 101 14 [1,4,13,12,3,7,0,11,9,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step378239 : Forces 13 101 14 [1,4,0,12,3,7,13,11,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step378240 : Forces 13 101 14 [1,4,0,12,3,7,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step305201 : Forces 13 101 13 [1,4,0,12,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step378237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378239⟩, True.intro⟩, True.intro⟩, step378240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378241 : Forces 13 101 14 [1,4,0,0,3,7,12,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step418934 : Forces 13 101 15 [1,4,13,0,3,7,12,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418935 : Forces 13 101 15 [1,4,13,14,3,7,12,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step418936 : Forces 13 101 15 [1,4,13,0,3,7,12,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378242 : Forces 13 101 14 [1,4,13,0,3,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step418934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378243 : Forces 13 101 14 [1,4,0,13,3,7,12,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step378244 : Forces 13 101 14 [1,4,0,0,3,7,12,11,9,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step305202 : Forces 13 101 13 [1,4,0,0,3,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step378241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378242⟩, step378243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305203 : Forces 13 101 13 [1,4,0,0,3,7,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212498 : Forces 13 101 12 [1,4,0,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step305199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305200⟩, step305201⟩, True.intro⟩, True.intro⟩, step305202⟩, True.intro⟩, True.intro⟩, step305203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305204 : Forces 13 101 13 [1,4,0,0,3,7,0,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step305205 : Forces 13 101 13 [1,4,12,0,3,7,0,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step378245 : Forces 13 101 14 [1,4,0,12,3,7,0,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step378246 : Forces 13 101 14 [1,4,13,12,3,7,0,0,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378247 : Forces 13 101 14 [1,4,0,12,3,7,13,0,9,11,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step378248 : Forces 13 101 14 [1,4,0,12,3,7,0,13,9,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step305206 : Forces 13 101 13 [1,4,0,12,3,7,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step378245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378247⟩, step378248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305207 : Forces 13 101 13 [1,4,0,0,3,7,12,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step378249 : Forces 13 101 14 [1,4,0,0,3,7,0,12,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378250 : Forces 13 101 14 [1,4,13,0,3,7,0,12,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418937 : Forces 13 101 15 [1,4,0,13,3,7,0,12,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418938 : Forces 13 101 15 [1,4,14,13,3,7,0,12,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418939 : Forces 13 101 15 [1,4,0,13,3,7,14,12,9,11,6,2] [] Required := by
  refine collision 6 8 8 11 26 ?_
  decide +kernel

theorem step378251 : Forces 13 101 14 [1,4,0,13,3,7,0,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step418937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378252 : Forces 13 101 14 [1,4,0,0,3,7,13,12,9,11,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step305208 : Forces 13 101 13 [1,4,0,0,3,7,0,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step378249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378250⟩, step378251⟩, True.intro⟩, True.intro⟩, step378252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212499 : Forces 13 101 12 [1,4,0,0,3,7,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step305204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305205⟩, step305206⟩, True.intro⟩, True.intro⟩, step305207⟩, step305208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135818 : Forces 13 101 11 [1,4,0,0,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step212494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212495⟩, step212496⟩, True.intro⟩, True.intro⟩, step212497⟩, step212498⟩, True.intro⟩, step212499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75848 : Forces 13 101 10 [1,4,0,0,3,7,0,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step135818
  decide +kernel

theorem step212500 : Forces 13 101 12 [1,4,0,0,3,7,0,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step212501 : Forces 13 101 12 [1,4,11,0,3,7,0,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212502 : Forces 13 101 12 [1,4,0,11,3,7,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step212503 : Forces 13 101 12 [1,4,0,0,3,7,11,0,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step305209 : Forces 13 101 13 [1,4,0,0,3,7,0,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step305210 : Forces 13 101 13 [1,4,12,0,3,7,0,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305211 : Forces 13 101 13 [1,4,0,12,3,7,0,11,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step378253 : Forces 13 101 14 [1,4,0,0,3,7,12,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step378254 : Forces 13 101 14 [1,4,13,0,3,7,12,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step378255 : Forces 13 101 14 [1,4,0,13,3,7,12,11,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step378256 : Forces 13 101 14 [1,4,0,0,3,7,12,11,13,9,6,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step305212 : Forces 13 101 13 [1,4,0,0,3,7,12,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step378253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378254⟩, step378255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378257 : Forces 13 101 14 [1,4,0,0,3,7,0,11,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378258 : Forces 13 101 14 [1,4,13,0,3,7,0,11,12,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step378259 : Forces 13 101 14 [1,4,0,13,3,7,0,11,12,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378260 : Forces 13 101 14 [1,4,0,0,3,7,13,11,12,9,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step305213 : Forces 13 101 13 [1,4,0,0,3,7,0,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step378257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378258⟩, step378259⟩, True.intro⟩, True.intro⟩, step378260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212504 : Forces 13 101 12 [1,4,0,0,3,7,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step305209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305210⟩, step305211⟩, True.intro⟩, True.intro⟩, step305212⟩, True.intro⟩, step305213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305214 : Forces 13 101 13 [1,4,0,0,3,7,0,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step305215 : Forces 13 101 13 [1,4,12,0,3,7,0,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305216 : Forces 13 101 13 [1,4,0,12,3,7,0,0,11,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step305217 : Forces 13 101 13 [1,4,0,0,3,7,12,0,11,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step378261 : Forces 13 101 14 [1,4,0,0,3,7,0,12,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378262 : Forces 13 101 14 [1,4,13,0,3,7,0,12,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step378263 : Forces 13 101 14 [1,4,0,13,3,7,0,12,11,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step378264 : Forces 13 101 14 [1,4,0,0,3,7,13,12,11,9,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step305218 : Forces 13 101 13 [1,4,0,0,3,7,0,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step378261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378262⟩, step378263⟩, True.intro⟩, True.intro⟩, step378264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212505 : Forces 13 101 12 [1,4,0,0,3,7,0,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step305214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305215⟩, step305216⟩, True.intro⟩, True.intro⟩, step305217⟩, step305218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135819 : Forces 13 101 11 [1,4,0,0,3,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step212500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212501⟩, step212502⟩, True.intro⟩, True.intro⟩, step212503⟩, step212504⟩, step212505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75849 : Forces 13 101 10 [1,4,0,0,3,7,0,0,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step135819
  decide +kernel

theorem step35673 : Forces 13 101 9 [1,4,0,0,3,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step75843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75844⟩, step75845⟩, True.intro⟩, True.intro⟩, step75846⟩, step75847⟩, step75848⟩, step75849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15883 : Forces 13 101 8 [1,4,0,0,3,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35673
  decide +kernel

theorem step75850 : Forces 13 101 10 [1,4,0,0,3,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135820 : Forces 13 101 11 [1,4,9,0,3,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step135821 : Forces 13 101 11 [1,4,9,10,3,0,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135822 : Forces 13 101 11 [1,4,9,0,3,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step212506 : Forces 13 101 12 [1,4,9,0,3,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212507 : Forces 13 101 12 [1,4,9,11,3,0,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212508 : Forces 13 101 12 [1,4,9,0,3,11,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305219 : Forces 13 101 13 [1,4,9,0,3,0,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305220 : Forces 13 101 13 [1,4,9,12,3,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step446792 : Forces 13 101 17 [1,4,9,0,3,12,7,10,11,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446793 : Forces 13 101 17 [1,4,9,16,3,12,7,10,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step446794 : Forces 13 101 17 [1,4,9,0,3,12,7,10,11,16,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step438743 : Forces 13 101 16 [1,4,9,0,3,12,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step446792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418940 : Forces 13 101 15 [1,4,9,0,3,12,7,10,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step438743
  decide +kernel

theorem step378265 : Forces 13 101 14 [1,4,9,0,3,12,7,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step418940
  decide +kernel

theorem step305221 : Forces 13 101 13 [1,4,9,0,3,12,7,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378265
  decide +kernel

theorem step438744 : Forces 13 101 16 [1,4,9,0,3,0,7,10,11,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438745 : Forces 13 101 16 [1,4,9,15,3,0,7,10,11,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step438746 : Forces 13 101 16 [1,4,9,0,3,15,7,10,11,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step418941 : Forces 13 101 15 [1,4,9,0,3,0,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step438744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438745⟩, True.intro⟩, step438746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378266 : Forces 13 101 14 [1,4,9,0,3,0,7,10,11,12,6,2] [] Required := by
  refine advance 0 3 ?_ step418941
  decide +kernel

theorem step305222 : Forces 13 101 13 [1,4,9,0,3,0,7,10,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step378266
  decide +kernel

theorem step212509 : Forces 13 101 12 [1,4,9,0,3,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step305219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305220⟩, True.intro⟩, step305221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212510 : Forces 13 101 12 [1,4,9,0,3,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step135823 : Forces 13 101 11 [1,4,9,0,3,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step212506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212507⟩, True.intro⟩, step212508⟩, True.intro⟩, True.intro⟩, step212509⟩, step212510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212511 : Forces 13 101 12 [1,4,9,0,3,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212512 : Forces 13 101 12 [1,4,9,11,3,0,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212513 : Forces 13 101 12 [1,4,9,0,3,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305223 : Forces 13 101 13 [1,4,9,0,3,0,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305224 : Forces 13 101 13 [1,4,9,12,3,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step446795 : Forces 13 101 17 [1,4,9,0,3,12,7,11,10,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446796 : Forces 13 101 17 [1,4,9,16,3,12,7,11,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step446797 : Forces 13 101 17 [1,4,9,0,3,12,7,11,10,16,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step438747 : Forces 13 101 16 [1,4,9,0,3,12,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step446795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418942 : Forces 13 101 15 [1,4,9,0,3,12,7,11,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step438747
  decide +kernel

theorem step378267 : Forces 13 101 14 [1,4,9,0,3,12,7,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step418942
  decide +kernel

theorem step305225 : Forces 13 101 13 [1,4,9,0,3,12,7,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378267
  decide +kernel

theorem step305226 : Forces 13 101 13 [1,4,9,0,3,0,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step212514 : Forces 13 101 12 [1,4,9,0,3,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step305223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305224⟩, True.intro⟩, step305225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305227 : Forces 13 101 13 [1,4,9,0,3,0,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305228 : Forces 13 101 13 [1,4,9,12,3,0,7,0,10,11,6,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step305229 : Forces 13 101 13 [1,4,9,0,3,12,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step305230 : Forces 13 101 13 [1,4,9,0,3,0,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212515 : Forces 13 101 12 [1,4,9,0,3,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step305227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305228⟩, True.intro⟩, step305229⟩, True.intro⟩, step305230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135824 : Forces 13 101 11 [1,4,9,0,3,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step212511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212512⟩, True.intro⟩, step212513⟩, True.intro⟩, step212514⟩, True.intro⟩, step212515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212516 : Forces 13 101 12 [1,4,9,0,3,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step212517 : Forces 13 101 12 [1,4,9,11,3,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212518 : Forces 13 101 12 [1,4,9,0,3,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step212519 : Forces 13 101 12 [1,4,9,0,3,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step305231 : Forces 13 101 13 [1,4,9,0,3,0,7,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305232 : Forces 13 101 13 [1,4,9,12,3,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step305233 : Forces 13 101 13 [1,4,9,0,3,12,7,0,11,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x112107162106),(3334,p 0x4210)] ?_
  decide +kernel

theorem step438748 : Forces 13 101 16 [1,4,9,0,3,0,7,12,11,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438749 : Forces 13 101 16 [1,4,9,15,3,0,7,12,11,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step438750 : Forces 13 101 16 [1,4,9,0,3,15,7,12,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step418943 : Forces 13 101 15 [1,4,9,0,3,0,7,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step438748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438749⟩, True.intro⟩, step438750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378268 : Forces 13 101 14 [1,4,9,0,3,0,7,12,11,10,6,2] [] Required := by
  refine advance 0 3 ?_ step418943
  decide +kernel

theorem step305234 : Forces 13 101 13 [1,4,9,0,3,0,7,12,11,10,6,2] [] Required := by
  refine advance 1 3 ?_ step378268
  decide +kernel

theorem step212520 : Forces 13 101 12 [1,4,9,0,3,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step305231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305232⟩, True.intro⟩, step305233⟩, True.intro⟩, step305234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135825 : Forces 13 101 11 [1,4,9,0,3,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step212516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212517⟩, True.intro⟩, step212518⟩, True.intro⟩, step212519⟩, step212520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75851 : Forces 13 101 10 [1,4,9,0,3,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step135820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135821⟩, True.intro⟩, step135822⟩, True.intro⟩, step135823⟩, step135824⟩, step135825⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
