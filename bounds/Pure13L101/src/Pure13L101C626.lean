import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30242 : Forces 13 101 9 [1,0,0,0,5,0,7,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step118170 : Forces 13 101 11 [1,8,0,0,5,0,7,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step188330 : Forces 13 101 12 [1,8,10,0,5,0,7,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188331 : Forces 13 101 12 [1,8,10,11,5,0,7,0,3,0,2,4] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step188332 : Forces 13 101 12 [1,8,10,0,5,11,7,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step188333 : Forces 13 101 12 [1,8,10,0,5,0,7,11,3,0,2,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step188334 : Forces 13 101 12 [1,8,10,0,5,0,7,0,3,11,2,4] [] Required := by
  refine priced 9999 [(588,p 0x264a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step118171 : Forces 13 101 11 [1,8,10,0,5,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188331⟩, True.intro⟩, step188332⟩, True.intro⟩, step188333⟩, True.intro⟩, step188334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118172 : Forces 13 101 11 [1,8,0,10,5,0,7,0,3,0,2,4] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c9314398834518828c2),(132,p 0x19314932520e4c9314398834518828c2),(263,p 0x19314932520e4c8314398834518828c2),(395,p 0x193149264a0e3c731439882c418820c2),(131,p 0x193149264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step188335 : Forces 13 101 12 [1,8,0,0,5,10,7,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step276052 : Forces 13 101 13 [1,8,11,0,5,10,7,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276053 : Forces 13 101 13 [1,8,11,12,5,10,7,0,3,0,2,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step276054 : Forces 13 101 13 [1,8,11,0,5,10,7,12,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step276055 : Forces 13 101 13 [1,8,11,0,5,10,7,0,3,12,2,4] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step188336 : Forces 13 101 12 [1,8,11,0,5,10,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276054⟩, True.intro⟩, step276055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188337 : Forces 13 101 12 [1,8,0,11,5,10,7,0,3,0,2,4] [] Required := by
  refine priced 10002 [(429,p 0x64c524c9483894184a0a34518828c2),(285,p 0x64c524b928389418420a34518828c2),(572,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step188338 : Forces 13 101 12 [1,8,0,0,5,10,7,11,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x326292314816a3912c518828c2)] ?_
  decide +kernel

theorem step188339 : Forces 13 101 12 [1,8,0,0,5,10,7,0,3,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step118173 : Forces 13 101 11 [1,8,0,0,5,10,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188336⟩, step188337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188338⟩, True.intro⟩, step188339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118174 : Forces 13 101 11 [1,8,0,0,5,0,7,10,3,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step118175 : Forces 13 101 11 [1,8,0,0,5,0,7,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step64064 : Forces 13 101 10 [1,8,0,0,5,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118171⟩, step118172⟩, True.intro⟩, step118173⟩, True.intro⟩, step118174⟩, True.intro⟩, step118175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30243 : Forces 13 101 9 [1,8,0,0,5,0,7,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64064
  decide +kernel

theorem step64065 : Forces 13 101 10 [1,0,8,0,5,0,7,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188340 : Forces 13 101 12 [1,9,8,0,5,0,7,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188341 : Forces 13 101 12 [1,9,8,11,5,0,7,0,3,0,2,4] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step188342 : Forces 13 101 12 [1,9,8,0,5,11,7,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step188343 : Forces 13 101 12 [1,9,8,0,5,0,7,11,3,0,2,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step188344 : Forces 13 101 12 [1,9,8,0,5,0,7,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118176 : Forces 13 101 11 [1,9,8,0,5,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188341⟩, True.intro⟩, step188342⟩, True.intro⟩, step188343⟩, True.intro⟩, step188344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64066 : Forces 13 101 10 [1,9,8,0,5,0,7,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118176
  decide +kernel

theorem step64067 : Forces 13 101 10 [1,0,8,9,5,0,7,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step64068 : Forces 13 101 10 [1,0,8,0,5,9,7,0,3,0,2,4] [] Required := by
  refine priced 51 [(1,p 0x193149325a0e250612828f1c831a3082),(2,p 0x193149325a0e250612828f1883162882),(3,p 0x64c524992838d14830e1882)] ?_
  decide +kernel

theorem step64069 : Forces 13 101 10 [1,0,8,0,5,0,7,9,3,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step64070 : Forces 13 101 10 [1,0,8,0,5,0,7,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f1483162882),(1,p 0x4c941c88e628d1083122082),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step30244 : Forces 13 101 9 [1,0,8,0,5,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64066⟩, True.intro⟩, step64067⟩, True.intro⟩, step64068⟩, True.intro⟩, step64069⟩, True.intro⟩, step64070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30245 : Forces 13 101 9 [1,0,0,8,5,0,7,0,3,0,2,4] [] Required := by
  refine priced 84 [(6,p 0x32629264b41c99062873107962882),(2,p 0x3262924c941c78e62873105922082),(1,p 0x3262924c941c78e628631048e1882)] ?_
  decide +kernel

theorem step30246 : Forces 13 101 9 [1,0,0,0,5,8,7,0,3,0,2,4] [] Required := by
  refine priced 10001 [(667,p 0x32629264941c4a0c25051e6962882),(666,p 0xc98a49325071a48e1882),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step30247 : Forces 13 101 9 [1,0,0,0,5,0,7,8,3,0,2,4] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30248 : Forces 13 101 9 [1,0,0,0,5,0,7,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xc92839320c51e5962882),(1,p 0x99283911cc51a4922082),(1,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step13922 : Forces 13 101 8 [1,0,0,0,5,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30243⟩, step30244⟩, step30245⟩, True.intro⟩, step30246⟩, True.intro⟩, step30247⟩, True.intro⟩, step30248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13923 : Forces 13 101 8 [1,0,0,0,5,0,0,7,3,0,2,4] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d320c51e5962882),(1,p 0x64c52462904d320c51a5962882),(2,p 0x631838a1082)] ?_
  decide +kernel

theorem step13924 : Forces 13 101 8 [1,0,0,0,5,0,0,0,3,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step13925 : Forces 13 101 8 [1,0,0,0,0,5,0,0,3,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step64071 : Forces 13 101 10 [1,7,0,0,0,5,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step118177 : Forces 13 101 11 [1,7,9,0,0,5,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step188345 : Forces 13 101 12 [1,7,9,10,0,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step188346 : Forces 13 101 12 [1,7,9,10,11,5,0,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step188347 : Forces 13 101 12 [1,7,9,10,0,5,11,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188348 : Forces 13 101 12 [1,7,9,10,0,5,0,11,3,0,2,4] [] Required := by
  refine priced 9997 [(222,p 0xc98a48c52099273131ca40c51862883142),(222,p 0x3262922d482649cc3c62903146),(889,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step188349 : Forces 13 101 12 [1,7,9,10,0,5,0,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118178 : Forces 13 101 11 [1,7,9,10,0,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188346⟩, True.intro⟩, step188347⟩, step188348⟩, True.intro⟩, step188349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188350 : Forces 13 101 12 [1,7,9,0,10,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188351 : Forces 13 101 12 [1,7,9,11,10,5,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(435,p 0x19314932992730939439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step188352 : Forces 13 101 12 [1,7,9,0,10,5,11,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step276056 : Forces 13 101 13 [1,7,9,0,10,5,0,11,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276057 : Forces 13 101 13 [1,7,9,12,10,5,0,11,3,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step276058 : Forces 13 101 13 [1,7,9,0,10,5,12,11,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step276059 : Forces 13 101 13 [1,7,9,0,10,5,0,11,3,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step188353 : Forces 13 101 12 [1,7,9,0,10,5,0,11,3,0,2,4] [] Required := by
  refine splitGap ?_ step276056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276057⟩, True.intro⟩, True.intro⟩, step276058⟩, True.intro⟩, True.intro⟩, step276059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188354 : Forces 13 101 12 [1,7,9,0,10,5,0,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118179 : Forces 13 101 11 [1,7,9,0,10,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188351⟩, True.intro⟩, True.intro⟩, step188352⟩, step188353⟩, True.intro⟩, step188354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188355 : Forces 13 101 12 [1,7,9,0,0,5,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188356 : Forces 13 101 12 [1,7,9,11,0,5,10,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step188357 : Forces 13 101 12 [1,7,9,0,11,5,10,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step276060 : Forces 13 101 13 [1,7,9,0,0,5,10,11,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step276061 : Forces 13 101 13 [1,7,9,12,0,5,10,11,3,0,2,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step276062 : Forces 13 101 13 [1,7,9,0,12,5,10,11,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step276063 : Forces 13 101 13 [1,7,9,0,0,5,10,11,3,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step188358 : Forces 13 101 12 [1,7,9,0,0,5,10,11,3,0,2,4] [] Required := by
  refine splitGap ?_ step276060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276061⟩, step276062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188359 : Forces 13 101 12 [1,7,9,0,0,5,10,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118180 : Forces 13 101 11 [1,7,9,0,0,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188356⟩, step188357⟩, True.intro⟩, True.intro⟩, step188358⟩, True.intro⟩, step188359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188360 : Forces 13 101 12 [1,7,9,0,0,5,0,10,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step276064 : Forces 13 101 13 [1,7,9,11,0,5,0,10,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step276065 : Forces 13 101 13 [1,7,9,11,12,5,0,10,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step276066 : Forces 13 101 13 [1,7,9,11,0,5,12,10,3,0,2,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step276067 : Forces 13 101 13 [1,7,9,11,0,5,0,10,3,12,2,4] [] Required := by
  refine collision 0 3 8 11 17 ?_
  decide +kernel

theorem step188361 : Forces 13 101 12 [1,7,9,11,0,5,0,10,3,0,2,4] [] Required := by
  refine splitGap ?_ step276064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276065⟩, True.intro⟩, step276066⟩, True.intro⟩, True.intro⟩, step276067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188362 : Forces 13 101 12 [1,7,9,0,11,5,0,10,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step188363 : Forces 13 101 12 [1,7,9,0,0,5,11,10,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188364 : Forces 13 101 12 [1,7,9,0,0,5,0,10,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118181 : Forces 13 101 11 [1,7,9,0,0,5,0,10,3,0,2,4] [] Required := by
  refine splitGap ?_ step188360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188361⟩, step188362⟩, True.intro⟩, step188363⟩, True.intro⟩, True.intro⟩, step188364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118182 : Forces 13 101 11 [1,7,9,0,0,5,0,0,3,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step64072 : Forces 13 101 10 [1,7,9,0,0,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118178⟩, step118179⟩, True.intro⟩, step118180⟩, step118181⟩, True.intro⟩, step118182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118183 : Forces 13 101 11 [1,7,0,9,0,5,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step118184 : Forces 13 101 11 [1,7,10,9,0,5,0,0,3,0,2,4] [] Required := by
  refine priced 10004 [(455,p 0x19314932992730f1ca40c51852882942),(227,p 0x64c524ba649cc3c62902946),(682,p 0x64c5249a649cc3c62902946)] ?_
  decide +kernel

theorem step188365 : Forces 13 101 12 [1,7,0,9,10,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step188366 : Forces 13 101 12 [1,7,11,9,10,5,0,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step276068 : Forces 13 101 13 [1,7,0,9,10,5,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276069 : Forces 13 101 13 [1,7,12,9,10,5,11,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step276070 : Forces 13 101 13 [1,7,0,9,10,5,11,12,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step276071 : Forces 13 101 13 [1,7,0,9,10,5,11,0,3,12,2,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step188367 : Forces 13 101 12 [1,7,0,9,10,5,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276070⟩, True.intro⟩, step276071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188368 : Forces 13 101 12 [1,7,0,9,10,5,0,11,3,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step188369 : Forces 13 101 12 [1,7,0,9,10,5,0,0,3,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x32992730839439c834518828c2),(1,p 0x1344739839ca1c318818c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step118185 : Forces 13 101 11 [1,7,0,9,10,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188367⟩, step188368⟩, True.intro⟩, step188369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188370 : Forces 13 101 12 [1,7,0,9,0,5,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step188371 : Forces 13 101 12 [1,7,11,9,0,5,10,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276072 : Forces 13 101 13 [1,7,0,9,11,5,10,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276073 : Forces 13 101 13 [1,7,12,9,11,5,10,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step276074 : Forces 13 101 13 [1,7,0,9,11,5,10,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276075 : Forces 13 101 13 [1,7,0,9,11,5,10,0,3,12,2,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step188372 : Forces 13 101 12 [1,7,0,9,11,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276074⟩, True.intro⟩, step276075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188373 : Forces 13 101 12 [1,7,0,9,0,5,10,11,3,0,2,4] [] Required := by
  refine priced 9997 [(123,p 0xc98a48c520628e31462649483c618830c2),(247,p 0x326292314826394834518828c2),(988,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step188374 : Forces 13 101 12 [1,7,0,9,0,5,10,0,3,11,2,4] [] Required := by
  refine priced 10001 [(526,p 0x2e4a0e21061e39482c418820c2),(527,p 0x2e4a0e21061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step118186 : Forces 13 101 11 [1,7,0,9,0,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188371⟩, True.intro⟩, step188372⟩, True.intro⟩, True.intro⟩, step188373⟩, True.intro⟩, step188374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118187 : Forces 13 101 11 [1,7,0,9,0,5,0,10,3,0,2,4] [] Required := by
  refine priced 10002 [(417,p 0x19314918a41324e626394834518828c2),(208,p 0x19314918a41324e61e31482c418820c2),(625,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step118188 : Forces 13 101 11 [1,7,0,9,0,5,0,0,3,10,2,4] [] Required := by
  refine priced 16 [(2,p 0x5d320e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step64073 : Forces 13 101 10 [1,7,0,9,0,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118184⟩, True.intro⟩, step118185⟩, True.intro⟩, step118186⟩, step118187⟩, True.intro⟩, step118188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118189 : Forces 13 101 11 [1,7,0,0,9,5,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step188375 : Forces 13 101 12 [1,7,10,0,9,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188376 : Forces 13 101 12 [1,7,10,11,9,5,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(435,p 0x19314932992730939439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step276076 : Forces 13 101 13 [1,7,10,0,9,5,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276077 : Forces 13 101 13 [1,7,10,12,9,5,11,0,3,0,2,4] [] Required := by
  refine priced 10002 [(476,p 0x64c524c9283894184a0a),(953,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step361494 : Forces 13 101 14 [1,7,10,0,9,5,11,12,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361495 : Forces 13 101 14 [1,7,10,13,9,5,11,12,3,0,2,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step361496 : Forces 13 101 14 [1,7,10,0,9,5,11,12,3,13,2,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step276078 : Forces 13 101 13 [1,7,10,0,9,5,11,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step361494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276079 : Forces 13 101 13 [1,7,10,0,9,5,11,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188377 : Forces 13 101 12 [1,7,10,0,9,5,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276078⟩, True.intro⟩, step276079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188378 : Forces 13 101 12 [1,7,10,0,9,5,0,11,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step188379 : Forces 13 101 12 [1,7,10,0,9,5,0,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118190 : Forces 13 101 11 [1,7,10,0,9,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188376⟩, True.intro⟩, True.intro⟩, step188377⟩, step188378⟩, True.intro⟩, step188379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188380 : Forces 13 101 12 [1,7,0,10,9,5,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step188381 : Forces 13 101 12 [1,7,11,10,9,5,0,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step276080 : Forces 13 101 13 [1,7,0,10,9,5,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276081 : Forces 13 101 13 [1,7,12,10,9,5,11,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step276082 : Forces 13 101 13 [1,7,0,10,9,5,11,12,3,0,2,4] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step276083 : Forces 13 101 13 [1,7,0,10,9,5,11,0,3,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step188382 : Forces 13 101 12 [1,7,0,10,9,5,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276082⟩, True.intro⟩, step276083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188383 : Forces 13 101 12 [1,7,0,10,9,5,0,11,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step188384 : Forces 13 101 12 [1,7,0,10,9,5,0,0,3,11,2,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step118191 : Forces 13 101 11 [1,7,0,10,9,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188382⟩, step188383⟩, True.intro⟩, step188384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188385 : Forces 13 101 12 [1,7,0,0,9,5,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step276084 : Forces 13 101 13 [1,7,11,0,9,5,10,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361497 : Forces 13 101 14 [1,7,11,12,9,5,10,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361498 : Forces 13 101 14 [1,7,11,12,9,5,10,13,3,0,2,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step361499 : Forces 13 101 14 [1,7,11,12,9,5,10,0,3,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step276085 : Forces 13 101 13 [1,7,11,12,9,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361498⟩, True.intro⟩, step361499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276086 : Forces 13 101 13 [1,7,11,0,9,5,10,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276087 : Forces 13 101 13 [1,7,11,0,9,5,10,0,3,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step188386 : Forces 13 101 12 [1,7,11,0,9,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276086⟩, True.intro⟩, step276087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276088 : Forces 13 101 13 [1,7,0,11,9,5,10,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276089 : Forces 13 101 13 [1,7,12,11,9,5,10,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step276090 : Forces 13 101 13 [1,7,0,11,9,5,10,12,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step276091 : Forces 13 101 13 [1,7,0,11,9,5,10,0,3,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step188387 : Forces 13 101 12 [1,7,0,11,9,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276090⟩, True.intro⟩, step276091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188388 : Forces 13 101 12 [1,7,0,0,9,5,10,11,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step188389 : Forces 13 101 12 [1,7,0,0,9,5,10,0,3,11,2,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step118192 : Forces 13 101 11 [1,7,0,0,9,5,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188386⟩, step188387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188388⟩, True.intro⟩, step188389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118193 : Forces 13 101 11 [1,7,0,0,9,5,0,10,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f34518828c2),(555,p 0x19314918a41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step118194 : Forces 13 101 11 [1,7,0,0,9,5,0,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step64074 : Forces 13 101 10 [1,7,0,0,9,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118190⟩, step118191⟩, True.intro⟩, True.intro⟩, step118192⟩, step118193⟩, True.intro⟩, step118194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118195 : Forces 13 101 11 [1,7,0,0,0,5,9,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step188390 : Forces 13 101 12 [1,7,10,0,0,5,9,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188391 : Forces 13 101 12 [1,7,10,11,0,5,9,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276092 : Forces 13 101 13 [1,7,10,0,11,5,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276093 : Forces 13 101 13 [1,7,10,12,11,5,9,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step361500 : Forces 13 101 14 [1,7,10,0,11,5,9,12,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361501 : Forces 13 101 14 [1,7,10,13,11,5,9,12,3,0,2,4] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step361502 : Forces 13 101 14 [1,7,10,0,11,5,9,12,3,13,2,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step276094 : Forces 13 101 13 [1,7,10,0,11,5,9,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step361500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276095 : Forces 13 101 13 [1,7,10,0,11,5,9,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188392 : Forces 13 101 12 [1,7,10,0,11,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276094⟩, True.intro⟩, step276095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188393 : Forces 13 101 12 [1,7,10,0,0,5,9,11,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step188394 : Forces 13 101 12 [1,7,10,0,0,5,9,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118196 : Forces 13 101 11 [1,7,10,0,0,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188391⟩, step188392⟩, True.intro⟩, True.intro⟩, step188393⟩, True.intro⟩, step188394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188395 : Forces 13 101 12 [1,7,0,10,0,5,9,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step188396 : Forces 13 101 12 [1,7,11,10,0,5,9,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276096 : Forces 13 101 13 [1,7,0,10,11,5,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276097 : Forces 13 101 13 [1,7,12,10,11,5,9,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step276098 : Forces 13 101 13 [1,7,0,10,11,5,9,12,3,0,2,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step276099 : Forces 13 101 13 [1,7,0,10,11,5,9,0,3,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step188397 : Forces 13 101 12 [1,7,0,10,11,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276098⟩, True.intro⟩, step276099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188398 : Forces 13 101 12 [1,7,0,10,0,5,9,11,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step188399 : Forces 13 101 12 [1,7,0,10,0,5,9,0,3,11,2,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step118197 : Forces 13 101 11 [1,7,0,10,0,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188396⟩, True.intro⟩, step188397⟩, True.intro⟩, True.intro⟩, step188398⟩, True.intro⟩, step188399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188400 : Forces 13 101 12 [1,7,0,0,10,5,9,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step276100 : Forces 13 101 13 [1,7,11,0,10,5,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361503 : Forces 13 101 14 [1,7,11,12,10,5,9,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361504 : Forces 13 101 14 [1,7,11,12,10,5,9,13,3,0,2,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step361505 : Forces 13 101 14 [1,7,11,12,10,5,9,0,3,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step276101 : Forces 13 101 13 [1,7,11,12,10,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361504⟩, True.intro⟩, step361505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276102 : Forces 13 101 13 [1,7,11,0,10,5,9,12,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step276103 : Forces 13 101 13 [1,7,11,0,10,5,9,0,3,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step188401 : Forces 13 101 12 [1,7,11,0,10,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276102⟩, True.intro⟩, step276103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276104 : Forces 13 101 13 [1,7,0,11,10,5,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276105 : Forces 13 101 13 [1,7,12,11,10,5,9,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step276106 : Forces 13 101 13 [1,7,0,11,10,5,9,12,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step276107 : Forces 13 101 13 [1,7,0,11,10,5,9,0,3,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step188402 : Forces 13 101 12 [1,7,0,11,10,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276106⟩, True.intro⟩, step276107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188403 : Forces 13 101 12 [1,7,0,0,10,5,9,11,3,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step188404 : Forces 13 101 12 [1,7,0,0,10,5,9,0,3,11,2,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step118198 : Forces 13 101 11 [1,7,0,0,10,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188401⟩, step188402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188403⟩, True.intro⟩, step188404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118199 : Forces 13 101 11 [1,7,0,0,0,5,9,10,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step118200 : Forces 13 101 11 [1,7,0,0,0,5,9,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step64075 : Forces 13 101 10 [1,7,0,0,0,5,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118196⟩, step118197⟩, step118198⟩, True.intro⟩, True.intro⟩, step118199⟩, True.intro⟩, step118200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64076 : Forces 13 101 10 [1,7,0,0,0,5,0,9,3,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc4cf34518828c2),(1,p 0x3262922d482649cc44d2c418820c2),(1,p 0x3262922d482649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step64077 : Forces 13 101 10 [1,7,0,0,0,5,0,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step30249 : Forces 13 101 9 [1,7,0,0,0,5,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64072⟩, step64073⟩, step64074⟩, True.intro⟩, step64075⟩, step64076⟩, True.intro⟩, step64077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13926 : Forces 13 101 8 [1,7,0,0,0,5,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30249
  decide +kernel

end Pure13L101
