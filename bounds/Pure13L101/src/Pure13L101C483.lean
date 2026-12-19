import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6175 : Forces 13 101 7 [1,0,0,0,0,4,0,0,2,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step61365 : Forces 13 101 10 [1,6,0,0,0,4,0,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step114077 : Forces 13 101 11 [1,6,9,0,0,4,0,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step114078 : Forces 13 101 11 [1,6,9,10,0,4,0,0,2,0,5,3] [] Required := by
  refine priced 10002 [(278,p 0x1931492e992730f1ca40c51862883142),(1111,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step182046 : Forces 13 101 12 [1,6,9,0,10,4,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182047 : Forces 13 101 12 [1,6,9,11,10,4,0,0,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step182048 : Forces 13 101 12 [1,6,9,0,10,4,11,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step269785 : Forces 13 101 13 [1,6,9,0,10,4,0,11,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step269786 : Forces 13 101 13 [1,6,9,12,10,4,0,11,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step269787 : Forces 13 101 13 [1,6,9,0,10,4,12,11,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step269788 : Forces 13 101 13 [1,6,9,0,10,4,0,11,2,12,5,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step182049 : Forces 13 101 12 [1,6,9,0,10,4,0,11,2,0,5,3] [] Required := by
  refine splitGap ?_ step269785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269786⟩, True.intro⟩, True.intro⟩, step269787⟩, True.intro⟩, True.intro⟩, step269788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182050 : Forces 13 101 12 [1,6,9,0,10,4,0,0,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114079 : Forces 13 101 11 [1,6,9,0,10,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182047⟩, True.intro⟩, True.intro⟩, step182048⟩, step182049⟩, True.intro⟩, step182050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182051 : Forces 13 101 12 [1,6,9,0,0,4,10,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182052 : Forces 13 101 12 [1,6,9,11,0,4,10,0,2,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step182053 : Forces 13 101 12 [1,6,9,0,11,4,10,0,2,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step182054 : Forces 13 101 12 [1,6,9,0,0,4,10,11,2,0,5,3] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e68841842082102),(1428,p 0x1a2108)] ?_
  decide +kernel

theorem step182055 : Forces 13 101 12 [1,6,9,0,0,4,10,0,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114080 : Forces 13 101 11 [1,6,9,0,0,4,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182052⟩, step182053⟩, True.intro⟩, True.intro⟩, step182054⟩, True.intro⟩, step182055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182056 : Forces 13 101 12 [1,6,9,0,0,4,0,10,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step182057 : Forces 13 101 12 [1,6,9,11,0,4,0,10,2,0,5,3] [] Required := by
  refine priced 9999 [(235,p 0xc98a48c520a9273131ca40c51862883142),(118,p 0xc98a48c520992730f18a40c51852882942),(941,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step182058 : Forces 13 101 12 [1,6,9,0,11,4,0,10,2,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step182059 : Forces 13 101 12 [1,6,9,0,0,4,11,10,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step182060 : Forces 13 101 12 [1,6,9,0,0,4,0,10,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114081 : Forces 13 101 11 [1,6,9,0,0,4,0,10,2,0,5,3] [] Required := by
  refine splitGap ?_ step182056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182057⟩, step182058⟩, True.intro⟩, step182059⟩, True.intro⟩, True.intro⟩, step182060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114082 : Forces 13 101 11 [1,6,9,0,0,4,0,0,2,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step61366 : Forces 13 101 10 [1,6,9,0,0,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114078⟩, step114079⟩, True.intro⟩, step114080⟩, step114081⟩, True.intro⟩, step114082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114083 : Forces 13 101 11 [1,6,0,9,0,4,0,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114084 : Forces 13 101 11 [1,6,10,9,0,4,0,0,2,0,5,3] [] Required := by
  refine priced 10002 [(278,p 0x1931492e992730f1ca40c51862883142),(1111,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step182061 : Forces 13 101 12 [1,6,0,9,10,4,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182062 : Forces 13 101 12 [1,6,11,9,10,4,0,0,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269789 : Forces 13 101 13 [1,6,0,9,10,4,11,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269790 : Forces 13 101 13 [1,6,12,9,10,4,11,0,2,0,5,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step269791 : Forces 13 101 13 [1,6,0,9,10,4,11,12,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269792 : Forces 13 101 13 [1,6,0,9,10,4,11,0,2,12,5,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step182063 : Forces 13 101 12 [1,6,0,9,10,4,11,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269791⟩, True.intro⟩, step269792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182064 : Forces 13 101 12 [1,6,0,9,10,4,0,11,2,0,5,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step182065 : Forces 13 101 12 [1,6,0,9,10,4,0,0,2,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step114085 : Forces 13 101 11 [1,6,0,9,10,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182063⟩, step182064⟩, True.intro⟩, step182065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114086 : Forces 13 101 11 [1,6,0,9,0,4,10,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step114087 : Forces 13 101 11 [1,6,0,9,0,4,0,10,2,0,5,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41524e626394834618830c2),(1,p 0x19314916a41324e61e31482c418820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step114088 : Forces 13 101 11 [1,6,0,9,0,4,0,0,2,10,5,3] [] Required := by
  refine priced 10000 [(238,p 0x65524e61e394824418820c2),(952,p 0x5531ce61e314824418820c2),(715,p 0x5511ce61a314824318818c2),(952,p 0x739c294a)] ?_
  decide +kernel

theorem step61367 : Forces 13 101 10 [1,6,0,9,0,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114084⟩, True.intro⟩, step114085⟩, True.intro⟩, step114086⟩, step114087⟩, True.intro⟩, step114088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114089 : Forces 13 101 11 [1,6,0,0,9,4,0,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step182066 : Forces 13 101 12 [1,6,10,0,9,4,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182067 : Forces 13 101 12 [1,6,10,11,9,4,0,0,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269793 : Forces 13 101 13 [1,6,10,0,9,4,11,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269794 : Forces 13 101 13 [1,6,10,12,9,4,11,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step450533 : Forces 13 101 19 [1,6,10,0,9,4,11,12,2,0,5,3] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450534 : Forces 13 101 19 [1,6,10,18,9,4,11,12,2,0,5,3] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step450535 : Forces 13 101 19 [1,6,10,0,9,4,11,12,2,18,5,3] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step449407 : Forces 13 101 18 [1,6,10,0,9,4,11,12,2,0,5,3] [] Required := by
  refine splitGap ?_ step450533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445185 : Forces 13 101 17 [1,6,10,0,9,4,11,12,2,0,5,3] [] Required := by
  refine advance 0 3 ?_ step449407
  decide +kernel

theorem step434180 : Forces 13 101 16 [1,6,10,0,9,4,11,12,2,0,5,3] [] Required := by
  refine advance 1 3 ?_ step445185
  decide +kernel

theorem step408842 : Forces 13 101 15 [1,6,10,0,9,4,11,12,2,0,5,3] [] Required := by
  refine advance 5 7 ?_ step434180
  decide +kernel

theorem step358700 : Forces 13 101 14 [1,6,10,0,9,4,11,12,2,0,5,3] [] Required := by
  refine advance 7 9 ?_ step408842
  decide +kernel

theorem step269795 : Forces 13 101 13 [1,6,10,0,9,4,11,12,2,0,5,3] [] Required := by
  refine advance 4 6 ?_ step358700
  decide +kernel

theorem step269796 : Forces 13 101 13 [1,6,10,0,9,4,11,0,2,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step182068 : Forces 13 101 12 [1,6,10,0,9,4,11,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269795⟩, True.intro⟩, step269796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182069 : Forces 13 101 12 [1,6,10,0,9,4,0,11,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182070 : Forces 13 101 12 [1,6,10,0,9,4,0,0,2,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step114090 : Forces 13 101 11 [1,6,10,0,9,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182067⟩, True.intro⟩, True.intro⟩, step182068⟩, step182069⟩, True.intro⟩, step182070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182071 : Forces 13 101 12 [1,6,0,10,9,4,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182072 : Forces 13 101 12 [1,6,11,10,9,4,0,0,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269797 : Forces 13 101 13 [1,6,0,10,9,4,11,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269798 : Forces 13 101 13 [1,6,12,10,9,4,11,0,2,0,5,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step269799 : Forces 13 101 13 [1,6,0,10,9,4,11,12,2,0,5,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step269800 : Forces 13 101 13 [1,6,0,10,9,4,11,0,2,12,5,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step182073 : Forces 13 101 12 [1,6,0,10,9,4,11,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269799⟩, True.intro⟩, step269800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182074 : Forces 13 101 12 [1,6,0,10,9,4,0,11,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182075 : Forces 13 101 12 [1,6,0,10,9,4,0,0,2,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step114091 : Forces 13 101 11 [1,6,0,10,9,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182073⟩, step182074⟩, True.intro⟩, step182075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182076 : Forces 13 101 12 [1,6,0,0,9,4,10,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269801 : Forces 13 101 13 [1,6,11,0,9,4,10,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269802 : Forces 13 101 13 [1,6,11,12,9,4,10,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269803 : Forces 13 101 13 [1,6,11,0,9,4,10,12,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269804 : Forces 13 101 13 [1,6,11,0,9,4,10,0,2,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step182077 : Forces 13 101 12 [1,6,11,0,9,4,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269803⟩, True.intro⟩, step269804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269805 : Forces 13 101 13 [1,6,0,11,9,4,10,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269806 : Forces 13 101 13 [1,6,12,11,9,4,10,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269807 : Forces 13 101 13 [1,6,0,11,9,4,10,12,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269808 : Forces 13 101 13 [1,6,0,11,9,4,10,0,2,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step182078 : Forces 13 101 12 [1,6,0,11,9,4,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269807⟩, True.intro⟩, step269808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182079 : Forces 13 101 12 [1,6,0,0,9,4,10,11,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182080 : Forces 13 101 12 [1,6,0,0,9,4,10,0,2,11,5,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step114092 : Forces 13 101 11 [1,6,0,0,9,4,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182077⟩, step182078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182079⟩, True.intro⟩, step182080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182081 : Forces 13 101 12 [1,6,0,0,9,4,0,10,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step408843 : Forces 13 101 15 [1,6,11,0,9,4,0,10,2,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408844 : Forces 13 101 15 [1,6,11,14,9,4,0,10,2,0,5,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step408845 : Forces 13 101 15 [1,6,11,0,9,4,14,10,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step408846 : Forces 13 101 15 [1,6,11,0,9,4,0,10,2,14,5,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102)] ?_
  decide +kernel

theorem step358701 : Forces 13 101 14 [1,6,11,0,9,4,0,10,2,0,5,3] [] Required := by
  refine splitGap ?_ step408843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408844⟩, True.intro⟩, True.intro⟩, step408845⟩, True.intro⟩, True.intro⟩, step408846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269809 : Forces 13 101 13 [1,6,11,0,9,4,0,10,2,0,5,3] [] Required := by
  refine advance 4 6 ?_ step358701
  decide +kernel

theorem step182082 : Forces 13 101 12 [1,6,11,0,9,4,0,10,2,0,5,3] [] Required := by
  refine advance 7 9 ?_ step269809
  decide +kernel

theorem step182083 : Forces 13 101 12 [1,6,0,11,9,4,0,10,2,0,5,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c834518828c2),(172,p 0x64c52462904c939839ca2c518828c2)] ?_
  decide +kernel

theorem step182084 : Forces 13 101 12 [1,6,0,0,9,4,11,10,2,0,5,3] [] Required := by
  refine priced 9997 [(588,p 0x326292314814a38d2c418820c2),(588,p 0x19314914a40d24418820c2),(2353,p 0x1218c6)] ?_
  decide +kernel

theorem step182085 : Forces 13 101 12 [1,6,0,0,9,4,0,10,2,11,5,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step114093 : Forces 13 101 11 [1,6,0,0,9,4,0,10,2,0,5,3] [] Required := by
  refine splitGap ?_ step182081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182082⟩, step182083⟩, True.intro⟩, True.intro⟩, step182084⟩, True.intro⟩, True.intro⟩, step182085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114094 : Forces 13 101 11 [1,6,0,0,9,4,0,0,2,10,5,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61368 : Forces 13 101 10 [1,6,0,0,9,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114090⟩, step114091⟩, True.intro⟩, True.intro⟩, step114092⟩, step114093⟩, True.intro⟩, step114094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114095 : Forces 13 101 11 [1,6,0,0,0,4,9,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step182086 : Forces 13 101 12 [1,6,10,0,0,4,9,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182087 : Forces 13 101 12 [1,6,10,11,0,4,9,0,2,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step269810 : Forces 13 101 13 [1,6,10,0,11,4,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269811 : Forces 13 101 13 [1,6,10,12,11,4,9,0,2,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step269812 : Forces 13 101 13 [1,6,10,0,11,4,9,12,2,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149162106),(5000,p 0x2108)] ?_
  decide +kernel

theorem step269813 : Forces 13 101 13 [1,6,10,0,11,4,9,0,2,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step182088 : Forces 13 101 12 [1,6,10,0,11,4,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269812⟩, True.intro⟩, step269813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182089 : Forces 13 101 12 [1,6,10,0,0,4,9,11,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step182090 : Forces 13 101 12 [1,6,10,0,0,4,9,0,2,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step114096 : Forces 13 101 11 [1,6,10,0,0,4,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182087⟩, step182088⟩, True.intro⟩, True.intro⟩, step182089⟩, True.intro⟩, step182090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114097 : Forces 13 101 11 [1,6,0,10,0,4,9,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step182091 : Forces 13 101 12 [1,6,0,0,10,4,9,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269814 : Forces 13 101 13 [1,6,11,0,10,4,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269815 : Forces 13 101 13 [1,6,11,12,10,4,9,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269816 : Forces 13 101 13 [1,6,11,0,10,4,9,12,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269817 : Forces 13 101 13 [1,6,11,0,10,4,9,0,2,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step182092 : Forces 13 101 12 [1,6,11,0,10,4,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269816⟩, True.intro⟩, step269817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269818 : Forces 13 101 13 [1,6,0,11,10,4,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269819 : Forces 13 101 13 [1,6,12,11,10,4,9,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269820 : Forces 13 101 13 [1,6,0,11,10,4,9,12,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269821 : Forces 13 101 13 [1,6,0,11,10,4,9,0,2,12,5,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step182093 : Forces 13 101 12 [1,6,0,11,10,4,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269820⟩, True.intro⟩, step269821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182094 : Forces 13 101 12 [1,6,0,0,10,4,9,11,2,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step182095 : Forces 13 101 12 [1,6,0,0,10,4,9,0,2,11,5,3] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step114098 : Forces 13 101 11 [1,6,0,0,10,4,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182092⟩, step182093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182094⟩, True.intro⟩, step182095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114099 : Forces 13 101 11 [1,6,0,0,0,4,9,10,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a903cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step114100 : Forces 13 101 11 [1,6,0,0,0,4,9,0,2,10,5,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61369 : Forces 13 101 10 [1,6,0,0,0,4,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114096⟩, step114097⟩, step114098⟩, True.intro⟩, True.intro⟩, step114099⟩, True.intro⟩, step114100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114101 : Forces 13 101 11 [1,6,0,0,0,4,0,9,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step269822 : Forces 13 101 13 [1,6,10,0,0,4,0,9,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step269823 : Forces 13 101 13 [1,6,10,12,0,4,0,9,2,0,5,3] [] Required := by
  refine priced 9999 [(312,p 0xc98a48c520a9273131ca40c51862883142),(313,p 0x3262922d482649cc3c62902946),(625,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step269824 : Forces 13 101 13 [1,6,10,0,12,4,0,9,2,0,5,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step269825 : Forces 13 101 13 [1,6,10,0,0,4,12,9,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step269826 : Forces 13 101 13 [1,6,10,0,0,4,0,9,2,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step182096 : Forces 13 101 12 [1,6,10,0,0,4,0,9,2,0,5,3] [] Required := by
  refine splitGap ?_ step269822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269823⟩, step269824⟩, True.intro⟩, step269825⟩, True.intro⟩, True.intro⟩, step269826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114102 : Forces 13 101 11 [1,6,10,0,0,4,0,9,2,0,5,3] [] Required := by
  refine advance 7 9 ?_ step182096
  decide +kernel

theorem step114103 : Forces 13 101 11 [1,6,0,10,0,4,0,9,2,0,5,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41524e626394834618830c2),(1,p 0x19314916a41324e61e31482c418820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step114104 : Forces 13 101 11 [1,6,0,0,10,4,0,9,2,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f34518828c2),(527,p 0x19314918a41324e610728d34418820c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step114105 : Forces 13 101 11 [1,6,0,0,0,4,10,9,2,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a903cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step114106 : Forces 13 101 11 [1,6,0,0,0,4,0,9,2,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61370 : Forces 13 101 10 [1,6,0,0,0,4,0,9,2,0,5,3] [] Required := by
  refine splitGap ?_ step114101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114102⟩, step114103⟩, step114104⟩, True.intro⟩, step114105⟩, True.intro⟩, True.intro⟩, step114106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61371 : Forces 13 101 10 [1,6,0,0,0,4,0,0,2,9,5,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28800 : Forces 13 101 9 [1,6,0,0,0,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61366⟩, step61367⟩, step61368⟩, True.intro⟩, step61369⟩, step61370⟩, True.intro⟩, step61371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13216 : Forces 13 101 8 [1,6,0,0,0,4,0,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28800
  decide +kernel

theorem step6176 : Forces 13 101 7 [1,6,0,0,0,4,0,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step13216
  decide +kernel

theorem step13217 : Forces 13 101 8 [1,0,6,0,0,4,0,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step13218 : Forces 13 101 8 [1,7,6,0,0,4,0,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13219 : Forces 13 101 8 [1,0,6,7,0,4,0,0,2,0,5,3] [] Required := by
  refine priced 10003 [(1429,p 0x32629255324e61e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step61372 : Forces 13 101 10 [1,0,6,0,7,4,0,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step269827 : Forces 13 101 13 [1,9,6,0,7,4,0,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step269828 : Forces 13 101 13 [1,9,6,12,7,4,0,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step269829 : Forces 13 101 13 [1,9,6,0,7,4,12,0,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step269830 : Forces 13 101 13 [1,9,6,0,7,4,0,12,2,0,5,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step269831 : Forces 13 101 13 [1,9,6,0,7,4,0,0,2,12,5,3] [] Required := by
  refine priced 10002 [(556,p 0x2a88e730739468c41842082102),(2222,p 0x134473982908),(555,p 0x133c73982908)] ?_
  decide +kernel

theorem step182097 : Forces 13 101 12 [1,9,6,0,7,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269828⟩, True.intro⟩, True.intro⟩, step269829⟩, step269830⟩, True.intro⟩, step269831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114107 : Forces 13 101 11 [1,9,6,0,7,4,0,0,2,0,5,3] [] Required := by
  refine advance 4 6 ?_ step182097
  decide +kernel

theorem step61373 : Forces 13 101 10 [1,9,6,0,7,4,0,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step114107
  decide +kernel

theorem step61374 : Forces 13 101 10 [1,0,6,9,7,4,0,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step61375 : Forces 13 101 10 [1,0,6,0,7,4,9,0,2,0,5,3] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x64c524992838b10830e1882)] ?_
  decide +kernel

theorem step61376 : Forces 13 101 10 [1,0,6,0,7,4,0,9,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step61377 : Forces 13 101 10 [1,0,6,0,7,4,0,0,2,9,5,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step28801 : Forces 13 101 9 [1,0,6,0,7,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61373⟩, True.intro⟩, step61374⟩, True.intro⟩, True.intro⟩, step61375⟩, step61376⟩, True.intro⟩, step61377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13220 : Forces 13 101 8 [1,0,6,0,7,4,0,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28801
  decide +kernel

theorem step13221 : Forces 13 101 8 [1,0,6,0,0,4,7,0,2,0,5,3] [] Required := by
  refine priced 10003 [(85,p 0x32629254941c4a0c4cf1883122082),(1229,p 0x3262924c941c4a0c3cd1483122082),(296,p 0x3262924c941c4a0c3c910830e1882),(43,p 0x19314912840f10840e1882),(381,p 0x18a50a1082)] ?_
  decide +kernel

theorem step13222 : Forces 13 101 8 [1,0,6,0,0,4,0,7,2,0,5,3] [] Required := by
  refine priced 10004 [(732,p 0x32629231482649cc4cd1883162882),(488,p 0x32629229482649cc3cb1083122082),(609,p 0xa1082)] ?_
  decide +kernel

theorem step13223 : Forces 13 101 8 [1,0,6,0,0,4,0,0,2,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6177 : Forces 13 101 7 [1,0,6,0,0,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13218⟩, True.intro⟩, step13219⟩, step13220⟩, True.intro⟩, step13221⟩, step13222⟩, True.intro⟩, step13223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6178 : Forces 13 101 7 [1,0,0,6,0,4,0,0,2,0,5,3] [] Required := by
  refine priced 10004 [(55,p 0x64c524caa49cc4c72906962882),(361,p 0x64c524ca649cc3c72906962882),(221,p 0x64c524ba649cc3c72905922082),(388,p 0x64c524aa649cc3c72905922082),(222,p 0x64c524aa649cc3c62905922082),(27,p 0x64c52499e39cc3c629038a1082),(817,p 0xa1082)] ?_
  decide +kernel

theorem step13224 : Forces 13 101 8 [1,0,0,0,6,4,0,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step13225 : Forces 13 101 8 [1,7,0,0,6,4,0,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13226 : Forces 13 101 8 [1,0,7,0,6,4,0,0,2,0,5,3] [] Required := by
  refine priced 9998 [(357,p 0x32629265524e612728f18831a3082),(357,p 0x32629265524e612728f1883162882),(476,p 0x3262924d11ce60e728b10830e1882),(239,p 0x1ce70a1082),(595,p 0xa1082)] ?_
  decide +kernel

theorem step13227 : Forces 13 101 8 [1,0,0,7,6,4,0,0,2,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0x32629265924e612728739069a3082),(123,p 0x32629265324e612728739069a3082),(247,p 0x32629265324e61272873906962882),(618,p 0x1931492698e730739458e1882)] ?_
  decide +kernel

theorem step13228 : Forces 13 101 8 [1,0,0,0,6,4,7,0,2,0,5,3] [] Required := by
  refine priced 4998 [(128,p 0x32629264c41c5a0c29052679e3882),(513,p 0x193149264a0e21061a58e1882),(513,p 0x38a1082)] ?_
  decide +kernel

theorem step13229 : Forces 13 101 8 [1,0,0,0,6,4,0,7,2,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a49cc24e51a6962882)] ?_
  decide +kernel

theorem step13230 : Forces 13 101 8 [1,0,0,0,6,4,0,0,2,7,5,3] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc24e52279a3082),(128,p 0xcae59cc20e52269a3082),(45,p 0xcaa51cc20e51e69a3082),(21,p 0xca241cc20e51e6922082),(12,p 0xca241cc20e51a4922082),(145,p 0xca241cc1ce51a4922082),(762,p 0xaa241cc1ce51a4922082),(21,p 0xaa241cc1ce51a48e1882),(157,p 0xaa241cc1ce51a38e1882),(20,p 0x9a241cc1ce51a38e1882),(140,p 0x8a241cc1ce51a38e1882),(66,p 0x45120e61238e1882),(140,p 0x44f1ce61238e1882)] ?_
  decide +kernel

theorem step6179 : Forces 13 101 7 [1,0,0,0,6,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13225⟩, step13226⟩, step13227⟩, True.intro⟩, True.intro⟩, step13228⟩, step13229⟩, True.intro⟩, step13230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6180 : Forces 13 101 7 [1,0,0,0,0,4,6,0,2,0,5,3] [] Required := by
  refine priced 10002 [(1000,p 0x64c524992838941879e5922082),(667,p 0x64c524992838941879648e1882),(333,p 0x529438a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6181 : Forces 13 101 7 [1,0,0,0,0,4,0,6,2,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

theorem step6182 : Forces 13 101 7 [1,0,0,0,0,4,0,0,2,6,5,3] [] Required := by
  refine collision 8 10 10 12 8 ?_
  decide +kernel

theorem step2383 : Forces 13 101 6 [1,0,0,0,0,4,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step6175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6176⟩, step6177⟩, step6178⟩, step6179⟩, True.intro⟩, step6180⟩, step6181⟩, True.intro⟩, step6182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2384 : Forces 13 101 6 [1,0,0,0,0,0,4,0,2,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a49925072689e5962882),(1,p 0x32c98a49325072279a4922082),(1,p 0xc98a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
