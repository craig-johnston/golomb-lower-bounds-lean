import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10205 : Forces 13 101 8 [1,2,0,0,4,0,0,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10206 : Forces 13 101 8 [1,2,7,0,4,0,0,0,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x65955344831468a41852082902),(1,p 0x2a9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step10207 : Forces 13 101 8 [1,2,0,7,4,0,0,0,0,0,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step10208 : Forces 13 101 8 [1,2,0,0,4,7,0,0,0,0,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step21710 : Forces 13 101 9 [1,2,0,0,4,0,7,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21711 : Forces 13 101 9 [1,2,8,0,4,0,7,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21712 : Forces 13 101 9 [1,2,0,8,4,0,7,0,0,0,6,5] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(556,p 0x32caa4a0e44831439882c518828c2),(185,p 0x32caa4a0e44731439882c518828c2),(556,p 0x174c8420318c)] ?_
  decide +kernel

theorem step49235 : Forces 13 101 10 [1,2,0,0,4,8,7,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step49236 : Forces 13 101 10 [1,2,9,0,4,8,7,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49237 : Forces 13 101 10 [1,2,0,9,4,8,7,0,0,0,6,5] [] Required := by
  refine priced 10000 [(294,p 0xcb2c9483894184a0a34518828c2),(588,p 0xcb2b928388418420a2c518828c2),(589,p 0x32aa6420e1c318818c2)] ?_
  decide +kernel

theorem step49238 : Forces 13 101 10 [1,2,0,0,4,8,7,9,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step99907 : Forces 13 101 11 [1,2,0,0,4,8,7,0,9,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step99908 : Forces 13 101 11 [1,2,10,0,4,8,7,0,9,0,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step99909 : Forces 13 101 11 [1,2,0,10,4,8,7,0,9,0,6,5] [] Required := by
  refine priced 21 [(1,p 0x64c524c9483894184a0a34618830c2),(1,p 0x64c524b928389418420a2c518828c2)] ?_
  decide +kernel

theorem step99910 : Forces 13 101 11 [1,2,0,0,4,8,7,10,9,0,6,5] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step99911 : Forces 13 101 11 [1,2,0,0,4,8,7,0,9,10,6,5] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step49239 : Forces 13 101 10 [1,2,0,0,4,8,7,0,9,0,6,5] [] Required := by
  refine splitGap ?_ step99907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99908⟩, step99909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99910⟩, True.intro⟩, step99911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49240 : Forces 13 101 10 [1,2,0,0,4,8,7,0,0,9,6,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step21713 : Forces 13 101 9 [1,2,0,0,4,8,7,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49236⟩, step49237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49238⟩, step49239⟩, step49240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49241 : Forces 13 101 10 [1,2,0,0,4,0,7,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49242 : Forces 13 101 10 [1,2,9,0,4,0,7,8,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49243 : Forces 13 101 10 [1,2,0,9,4,0,7,8,0,0,6,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49244 : Forces 13 101 10 [1,2,0,0,4,9,7,8,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49245 : Forces 13 101 10 [1,2,0,0,4,0,7,8,9,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step49246 : Forces 13 101 10 [1,2,0,0,4,0,7,8,0,9,6,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step21714 : Forces 13 101 9 [1,2,0,0,4,0,7,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step49241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49242⟩, step49243⟩, True.intro⟩, step49244⟩, True.intro⟩, True.intro⟩, step49245⟩, step49246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49247 : Forces 13 101 10 [1,2,0,0,4,0,7,0,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49248 : Forces 13 101 10 [1,2,9,0,4,0,7,0,8,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49249 : Forces 13 101 10 [1,2,0,9,4,0,7,0,8,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step99912 : Forces 13 101 11 [1,2,0,0,4,9,7,0,8,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step99913 : Forces 13 101 11 [1,2,10,0,4,9,7,0,8,0,6,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step99914 : Forces 13 101 11 [1,2,0,10,4,9,7,0,8,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0xc98a4992d07128309414420834618830c2),(476,p 0x64c524a928388418420a2c518828c2),(1429,p 0x5294)] ?_
  decide +kernel

theorem step99915 : Forces 13 101 11 [1,2,0,0,4,9,7,10,8,0,6,5] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step99916 : Forces 13 101 11 [1,2,0,0,4,9,7,0,8,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step49250 : Forces 13 101 10 [1,2,0,0,4,9,7,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step99912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99913⟩, step99914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99915⟩, True.intro⟩, step99916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49251 : Forces 13 101 10 [1,2,0,0,4,0,7,9,8,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step99917 : Forces 13 101 11 [1,2,0,0,4,0,7,0,8,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step99918 : Forces 13 101 11 [1,2,10,0,4,0,7,0,8,9,6,5] [] Required := by
  refine priced 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step99919 : Forces 13 101 11 [1,2,0,10,4,0,7,0,8,9,6,5] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step99920 : Forces 13 101 11 [1,2,0,0,4,10,7,0,8,9,6,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step99921 : Forces 13 101 11 [1,2,0,0,4,0,7,10,8,9,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step49252 : Forces 13 101 10 [1,2,0,0,4,0,7,0,8,9,6,5] [] Required := by
  refine splitGap ?_ step99917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99918⟩, step99919⟩, True.intro⟩, step99920⟩, True.intro⟩, step99921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21715 : Forces 13 101 9 [1,2,0,0,4,0,7,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step49247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49248⟩, step49249⟩, True.intro⟩, step49250⟩, True.intro⟩, step49251⟩, True.intro⟩, step49252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49253 : Forces 13 101 10 [1,2,0,0,4,0,7,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49254 : Forces 13 101 10 [1,2,9,0,4,0,7,0,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49255 : Forces 13 101 10 [1,2,0,9,4,0,7,0,0,8,6,5] [] Required := by
  refine priced 10000 [(667,p 0xcae520e4c831439882c518828c2),(444,p 0xcaa4a0e44831439882c518828c2),(222,p 0x1321081a318a)] ?_
  decide +kernel

theorem step49256 : Forces 13 101 10 [1,2,0,0,4,9,7,0,0,8,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step99922 : Forces 13 101 11 [1,2,0,0,4,0,7,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99923 : Forces 13 101 11 [1,2,10,0,4,0,7,9,0,8,6,5] [] Required := by
  refine priced 4 [(1,p 0x264a503c63142908),(1,p 0x1294863182908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step99924 : Forces 13 101 11 [1,2,0,10,4,0,7,9,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99925 : Forces 13 101 11 [1,2,0,0,4,10,7,9,0,8,6,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step99926 : Forces 13 101 11 [1,2,0,0,4,0,7,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49257 : Forces 13 101 10 [1,2,0,0,4,0,7,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step99922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99923⟩, step99924⟩, True.intro⟩, step99925⟩, True.intro⟩, True.intro⟩, step99926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49258 : Forces 13 101 10 [1,2,0,0,4,0,7,0,9,8,6,5] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21716 : Forces 13 101 9 [1,2,0,0,4,0,7,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step49253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49254⟩, step49255⟩, True.intro⟩, step49256⟩, True.intro⟩, step49257⟩, step49258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10209 : Forces 13 101 8 [1,2,0,0,4,0,7,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step21710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21711⟩, step21712⟩, True.intro⟩, step21713⟩, True.intro⟩, step21714⟩, step21715⟩, step21716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21717 : Forces 13 101 9 [1,2,0,0,4,0,0,7,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21718 : Forces 13 101 9 [1,2,8,0,4,0,0,7,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21719 : Forces 13 101 9 [1,2,0,8,4,0,0,7,0,0,6,5] [] Required := by
  refine priced 10000 [(270,p 0x32c9894134c8314418834518828c2),(541,p 0x32c9894134c831439882c518828c2),(270,p 0x32c94941344831439882c518828c2)] ?_
  decide +kernel

theorem step49259 : Forces 13 101 10 [1,2,0,0,4,8,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49260 : Forces 13 101 10 [1,2,9,0,4,8,0,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49261 : Forces 13 101 10 [1,2,0,9,4,8,0,7,0,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49262 : Forces 13 101 10 [1,2,0,0,4,8,9,7,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step99927 : Forces 13 101 11 [1,2,0,0,4,8,0,7,9,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step99928 : Forces 13 101 11 [1,2,10,0,4,8,0,7,9,0,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step99929 : Forces 13 101 11 [1,2,0,10,4,8,0,7,9,0,6,5] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0xc98a48b520990730839439c82c518828c2)] ?_
  decide +kernel

theorem step99930 : Forces 13 101 11 [1,2,0,0,4,8,10,7,9,0,6,5] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step99931 : Forces 13 101 11 [1,2,0,0,4,8,0,7,9,10,6,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49263 : Forces 13 101 10 [1,2,0,0,4,8,0,7,9,0,6,5] [] Required := by
  refine splitGap ?_ step99927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99928⟩, step99929⟩, True.intro⟩, True.intro⟩, step99930⟩, True.intro⟩, True.intro⟩, step99931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99932 : Forces 13 101 11 [1,2,0,0,4,8,0,7,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step99933 : Forces 13 101 11 [1,2,10,0,4,8,0,7,0,9,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step99934 : Forces 13 101 11 [1,2,0,10,4,8,0,7,0,9,6,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step99935 : Forces 13 101 11 [1,2,0,0,4,8,10,7,0,9,6,5] [] Required := by
  refine priced 10006 [(556,p 0x64c4a05a4e252612929134618830c2),(555,p 0xa92940b1c318818c2),(556,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349041 : Forces 13 101 14 [1,2,0,0,4,8,0,7,10,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step349042 : Forces 13 101 14 [1,2,13,0,4,8,0,7,10,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349043 : Forces 13 101 14 [1,2,0,13,4,8,0,7,10,9,6,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step349044 : Forces 13 101 14 [1,2,0,0,4,8,13,7,10,9,6,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step253107 : Forces 13 101 13 [1,2,0,0,4,8,0,7,10,9,6,5] [] Required := by
  refine splitGap ?_ step349041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349042⟩, step349043⟩, True.intro⟩, True.intro⟩, step349044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165714 : Forces 13 101 12 [1,2,0,0,4,8,0,7,10,9,6,5] [] Required := by
  refine advance 4 6 ?_ step253107
  decide +kernel

theorem step99936 : Forces 13 101 11 [1,2,0,0,4,8,0,7,10,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165714
  decide +kernel

theorem step49264 : Forces 13 101 10 [1,2,0,0,4,8,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step99932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99933⟩, step99934⟩, True.intro⟩, True.intro⟩, step99935⟩, True.intro⟩, step99936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21720 : Forces 13 101 9 [1,2,0,0,4,8,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step49259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49260⟩, step49261⟩, True.intro⟩, True.intro⟩, step49262⟩, True.intro⟩, step49263⟩, step49264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49265 : Forces 13 101 10 [1,2,0,0,4,0,8,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49266 : Forces 13 101 10 [1,2,9,0,4,0,8,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49267 : Forces 13 101 10 [1,2,0,9,4,0,8,7,0,0,6,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49268 : Forces 13 101 10 [1,2,0,0,4,9,8,7,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49269 : Forces 13 101 10 [1,2,0,0,4,0,8,7,9,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step49270 : Forces 13 101 10 [1,2,0,0,4,0,8,7,0,9,6,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step21721 : Forces 13 101 9 [1,2,0,0,4,0,8,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step49265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49266⟩, step49267⟩, True.intro⟩, step49268⟩, True.intro⟩, True.intro⟩, step49269⟩, step49270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21722 : Forces 13 101 9 [1,2,0,0,4,0,0,7,8,0,6,5] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step49271 : Forces 13 101 10 [1,2,0,0,4,0,0,7,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49272 : Forces 13 101 10 [1,2,9,0,4,0,0,7,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49273 : Forces 13 101 10 [1,2,0,9,4,0,0,7,0,8,6,5] [] Required := by
  refine priced 10003 [(208,p 0xc9894154c8314418834618830c2),(209,p 0xc9894154c831441882c518828c2),(208,p 0xc98941544831441882c518828c2),(208,p 0xc98941344831439882c518828c2),(209,p 0xc94941344831439882c518828c2)] ?_
  decide +kernel

theorem step99937 : Forces 13 101 11 [1,2,0,0,4,9,0,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step99938 : Forces 13 101 11 [1,2,10,0,4,9,0,7,0,8,6,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step99939 : Forces 13 101 11 [1,2,0,10,4,9,0,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99940 : Forces 13 101 11 [1,2,0,0,4,9,10,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step99941 : Forces 13 101 11 [1,2,0,0,4,9,0,7,10,8,6,5] [] Required := by
  refine priced 33 [(2,p 0x1524e610728f2c518828c2),(1,p 0x1320e610728d2c518828c2),(2,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step49274 : Forces 13 101 10 [1,2,0,0,4,9,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step99937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99938⟩, step99939⟩, True.intro⟩, True.intro⟩, step99940⟩, True.intro⟩, step99941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99942 : Forces 13 101 11 [1,2,0,0,4,0,9,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99943 : Forces 13 101 11 [1,2,10,0,4,0,9,7,0,8,6,5] [] Required := by
  refine priced 4 [(1,p 0x264a503c63142908),(1,p 0x1294863182908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step99944 : Forces 13 101 11 [1,2,0,10,4,0,9,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99945 : Forces 13 101 11 [1,2,0,0,4,10,9,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step99946 : Forces 13 101 11 [1,2,0,0,4,0,9,7,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49275 : Forces 13 101 10 [1,2,0,0,4,0,9,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step99942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99943⟩, step99944⟩, True.intro⟩, step99945⟩, True.intro⟩, True.intro⟩, step99946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49276 : Forces 13 101 10 [1,2,0,0,4,0,0,7,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step21723 : Forces 13 101 9 [1,2,0,0,4,0,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step49271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49272⟩, step49273⟩, True.intro⟩, step49274⟩, step49275⟩, True.intro⟩, step49276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10210 : Forces 13 101 8 [1,2,0,0,4,0,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step21717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21718⟩, step21719⟩, True.intro⟩, step21720⟩, step21721⟩, True.intro⟩, step21722⟩, step21723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21724 : Forces 13 101 9 [1,2,0,0,4,0,0,0,7,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21725 : Forces 13 101 9 [1,2,8,0,4,0,0,0,7,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21726 : Forces 13 101 9 [1,2,0,8,4,0,0,0,7,0,6,5] [] Required := by
  refine priced 10000 [(741,p 0x3262926534c831439882c518828c2),(370,p 0x3262925d344731439882c518828c2),(370,p 0xa52879a318a)] ?_
  decide +kernel

theorem step49277 : Forces 13 101 10 [1,2,0,0,4,8,0,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step49278 : Forces 13 101 10 [1,2,9,0,4,8,0,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49279 : Forces 13 101 10 [1,2,0,9,4,8,0,0,7,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step99947 : Forces 13 101 11 [1,2,0,0,4,8,9,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step99948 : Forces 13 101 11 [1,2,10,0,4,8,9,0,7,0,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step99949 : Forces 13 101 11 [1,2,0,10,4,8,9,0,7,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0xc98a4992d07128309414420834618830c2),(476,p 0x64c524a928388418420a2c518828c2),(1429,p 0x5294)] ?_
  decide +kernel

theorem step99950 : Forces 13 101 11 [1,2,0,0,4,8,9,10,7,0,6,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step99951 : Forces 13 101 11 [1,2,0,0,4,8,9,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49280 : Forces 13 101 10 [1,2,0,0,4,8,9,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step99947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99948⟩, step99949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99950⟩, True.intro⟩, step99951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99952 : Forces 13 101 11 [1,2,0,0,4,8,0,9,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step99953 : Forces 13 101 11 [1,2,10,0,4,8,0,9,7,0,6,5] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step99954 : Forces 13 101 11 [1,2,0,10,4,8,0,9,7,0,6,5] [] Required := by
  refine priced 10004 [(122,p 0xc98a48c520992730839439c834518828c2),(488,p 0xc98a48c520992730839439c82c518828c2),(366,p 0xc98a48c520990730839439c82c518828c2),(122,p 0xc98a48a52098e730739439c82c518828c2),(365,p 0xa52839ce)] ?_
  decide +kernel

theorem step99955 : Forces 13 101 11 [1,2,0,0,4,8,10,9,7,0,6,5] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step99956 : Forces 13 101 11 [1,2,0,0,4,8,0,9,7,10,6,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49281 : Forces 13 101 10 [1,2,0,0,4,8,0,9,7,0,6,5] [] Required := by
  refine splitGap ?_ step99952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99953⟩, step99954⟩, True.intro⟩, True.intro⟩, step99955⟩, True.intro⟩, True.intro⟩, step99956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49282 : Forces 13 101 10 [1,2,0,0,4,8,0,0,7,9,6,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step21727 : Forces 13 101 9 [1,2,0,0,4,8,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49278⟩, step49279⟩, True.intro⟩, True.intro⟩, step49280⟩, step49281⟩, True.intro⟩, step49282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49283 : Forces 13 101 10 [1,2,0,0,4,0,8,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49284 : Forces 13 101 10 [1,2,9,0,4,0,8,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49285 : Forces 13 101 10 [1,2,0,9,4,0,8,0,7,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step99957 : Forces 13 101 11 [1,2,0,0,4,9,8,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step99958 : Forces 13 101 11 [1,2,10,0,4,9,8,0,7,0,6,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step99959 : Forces 13 101 11 [1,2,0,10,4,9,8,0,7,0,6,5] [] Required := by
  refine priced 9997 [(476,p 0xc98a4992d07128309414420834618830c2),(476,p 0x64c524a928388418420a2c518828c2),(1429,p 0x5294)] ?_
  decide +kernel

theorem step99960 : Forces 13 101 11 [1,2,0,0,4,9,8,10,7,0,6,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step99961 : Forces 13 101 11 [1,2,0,0,4,9,8,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49286 : Forces 13 101 10 [1,2,0,0,4,9,8,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step99957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99958⟩, step99959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99960⟩, True.intro⟩, step99961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49287 : Forces 13 101 10 [1,2,0,0,4,0,8,9,7,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step99962 : Forces 13 101 11 [1,2,0,0,4,0,8,0,7,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step99963 : Forces 13 101 11 [1,2,10,0,4,0,8,0,7,9,6,5] [] Required := by
  refine priced 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step99964 : Forces 13 101 11 [1,2,0,10,4,0,8,0,7,9,6,5] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step99965 : Forces 13 101 11 [1,2,0,0,4,10,8,0,7,9,6,5] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step99966 : Forces 13 101 11 [1,2,0,0,4,0,8,10,7,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49288 : Forces 13 101 10 [1,2,0,0,4,0,8,0,7,9,6,5] [] Required := by
  refine splitGap ?_ step99962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99963⟩, step99964⟩, True.intro⟩, step99965⟩, True.intro⟩, step99966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21728 : Forces 13 101 9 [1,2,0,0,4,0,8,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49284⟩, step49285⟩, True.intro⟩, step49286⟩, True.intro⟩, step49287⟩, True.intro⟩, step49288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21729 : Forces 13 101 9 [1,2,0,0,4,0,0,8,7,0,6,5] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step21730 : Forces 13 101 9 [1,2,0,0,4,0,0,0,7,8,6,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10211 : Forces 13 101 8 [1,2,0,0,4,0,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step21724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21725⟩, step21726⟩, True.intro⟩, step21727⟩, step21728⟩, step21729⟩, True.intro⟩, step21730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21731 : Forces 13 101 9 [1,2,0,0,4,0,0,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21732 : Forces 13 101 9 [1,2,8,0,4,0,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21733 : Forces 13 101 9 [1,2,0,8,4,0,0,0,0,7,6,5] [] Required := by
  refine priced 5001 [(104,p 0x196554c8314398834618830c2),(417,p 0x195d544831439882c518828c2),(104,p 0x9a279a318a),(104,p 0x79a318a)] ?_
  decide +kernel

theorem step49289 : Forces 13 101 10 [1,2,0,0,4,8,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step49290 : Forces 13 101 10 [1,2,9,0,4,8,0,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49291 : Forces 13 101 10 [1,2,0,9,4,8,0,0,0,7,6,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step49292 : Forces 13 101 10 [1,2,0,0,4,8,9,0,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step99967 : Forces 13 101 11 [1,2,0,0,4,8,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step99968 : Forces 13 101 11 [1,2,10,0,4,8,0,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99969 : Forces 13 101 11 [1,2,0,10,4,8,0,9,0,7,6,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step99970 : Forces 13 101 11 [1,2,0,0,4,8,10,9,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99971 : Forces 13 101 11 [1,2,0,0,4,8,0,9,10,7,6,5] [] Required := by
  refine priced 3 [(1,p 0x88e730d1c318818c2)] ?_
  decide +kernel

theorem step49293 : Forces 13 101 10 [1,2,0,0,4,8,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step99967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99968⟩, step99969⟩, True.intro⟩, True.intro⟩, step99970⟩, True.intro⟩, step99971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49294 : Forces 13 101 10 [1,2,0,0,4,8,0,0,9,7,6,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step21734 : Forces 13 101 9 [1,2,0,0,4,8,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49290⟩, step49291⟩, True.intro⟩, True.intro⟩, step49292⟩, step49293⟩, step49294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49295 : Forces 13 101 10 [1,2,0,0,4,0,8,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49296 : Forces 13 101 10 [1,2,9,0,4,0,8,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49297 : Forces 13 101 10 [1,2,0,9,4,0,8,0,0,7,6,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step49298 : Forces 13 101 10 [1,2,0,0,4,9,8,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step99972 : Forces 13 101 11 [1,2,0,0,4,0,8,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99973 : Forces 13 101 11 [1,2,10,0,4,0,8,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99974 : Forces 13 101 11 [1,2,0,10,4,0,8,9,0,7,6,5] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step99975 : Forces 13 101 11 [1,2,0,0,4,10,8,9,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99976 : Forces 13 101 11 [1,2,0,0,4,0,8,9,10,7,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step49299 : Forces 13 101 10 [1,2,0,0,4,0,8,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step99972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99973⟩, step99974⟩, True.intro⟩, step99975⟩, True.intro⟩, True.intro⟩, step99976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49300 : Forces 13 101 10 [1,2,0,0,4,0,8,0,9,7,6,5] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21735 : Forces 13 101 9 [1,2,0,0,4,0,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49296⟩, step49297⟩, True.intro⟩, step49298⟩, True.intro⟩, step49299⟩, step49300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49301 : Forces 13 101 10 [1,2,0,0,4,0,0,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49302 : Forces 13 101 10 [1,2,9,0,4,0,0,8,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49303 : Forces 13 101 10 [1,2,0,9,4,0,0,8,0,7,6,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step49304 : Forces 13 101 10 [1,2,0,0,4,9,0,8,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step99977 : Forces 13 101 11 [1,2,0,0,4,0,9,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99978 : Forces 13 101 11 [1,2,10,0,4,0,9,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99979 : Forces 13 101 11 [1,2,0,10,4,0,9,8,0,7,6,5] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step253108 : Forces 13 101 13 [1,2,0,0,4,10,9,8,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step253109 : Forces 13 101 13 [1,2,12,0,4,10,9,8,0,7,6,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step432148 : Forces 13 101 16 [1,2,0,12,4,10,9,8,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432149 : Forces 13 101 16 [1,2,15,12,4,10,9,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432150 : Forces 13 101 16 [1,2,0,12,4,10,9,8,15,7,6,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step403927 : Forces 13 101 15 [1,2,0,12,4,10,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step432148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349045 : Forces 13 101 14 [1,2,0,12,4,10,9,8,0,7,6,5] [] Required := by
  refine advance 4 6 ?_ step403927
  decide +kernel

theorem step253110 : Forces 13 101 13 [1,2,0,12,4,10,9,8,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349045
  decide +kernel

theorem step253111 : Forces 13 101 13 [1,2,0,0,4,10,9,8,12,7,6,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step165715 : Forces 13 101 12 [1,2,0,0,4,10,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step253108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253109⟩, step253110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99980 : Forces 13 101 11 [1,2,0,0,4,10,9,8,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165715
  decide +kernel

theorem step99981 : Forces 13 101 11 [1,2,0,0,4,0,9,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49305 : Forces 13 101 10 [1,2,0,0,4,0,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step99977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99978⟩, step99979⟩, True.intro⟩, step99980⟩, True.intro⟩, True.intro⟩, step99981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49306 : Forces 13 101 10 [1,2,0,0,4,0,0,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step21736 : Forces 13 101 9 [1,2,0,0,4,0,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step49301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49302⟩, step49303⟩, True.intro⟩, step49304⟩, step49305⟩, True.intro⟩, step49306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21737 : Forces 13 101 9 [1,2,0,0,4,0,0,0,8,7,6,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10212 : Forces 13 101 8 [1,2,0,0,4,0,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step21731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21732⟩, step21733⟩, True.intro⟩, step21734⟩, step21735⟩, step21736⟩, step21737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4085 : Forces 13 101 7 [1,2,0,0,4,0,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step10205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10206⟩, step10207⟩, True.intro⟩, step10208⟩, step10209⟩, step10210⟩, step10211⟩, step10212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1442 : Forces 13 101 6 [1,2,0,0,0,4,0,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc44f2c518828c2),(1,p 0xcb2cb29a641cc3cd24418820c2),(1,p 0xcb2ca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1443 : Forces 13 101 6 [1,2,5,0,0,4,0,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x6596595d524e62278c41862083102),(385,p 0x65965955320e61e68a41852082902),(384,p 0x6596574d320e61e58841842082102),(289,p 0x6596554d120e61e58841842082102),(384,p 0x6596554d11ce61a58841842082102),(1026,p 0x6595534c739c294a),(353,p 0x65755344739c294a),(96,p 0xc630529444739c294a),(352,p 0x318c14a50739c294a)] ?_
  decide +kernel

theorem step1444 : Forces 13 101 6 [1,2,0,5,0,4,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414834618830c2),(52,p 0x65965965524e622414834518820c2),(769,p 0x65965955320e61e394824418820c2),(154,p 0x65965955120e61a314824418820c2),(154,p 0x6596534d120e61a314824418820c2),(307,p 0x64c5ac4210),(770,p 0x325ad6)] ?_
  decide +kernel

end Pure13L101
