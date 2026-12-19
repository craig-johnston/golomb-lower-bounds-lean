import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24398 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step24399 : Forces 13 101 9 [1,2,8,0,7,0,0,6,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c96941544831468a41852082902),(1,p 0x2d6b1e318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24400 : Forces 13 101 9 [1,2,0,8,7,0,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step54774 : Forces 13 101 10 [1,2,0,0,7,8,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105883 : Forces 13 101 11 [1,2,9,0,7,8,0,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step105884 : Forces 13 101 11 [1,2,9,10,7,8,0,6,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step351219 : Forces 13 101 14 [1,2,9,0,7,8,10,6,0,5,0,4] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step351220 : Forces 13 101 14 [1,2,9,13,7,8,10,6,0,5,0,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step351221 : Forces 13 101 14 [1,2,9,0,7,8,10,6,13,5,0,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step351222 : Forces 13 101 14 [1,2,9,0,7,8,10,6,0,5,13,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step258662 : Forces 13 101 13 [1,2,9,0,7,8,10,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step351219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step351220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351221⟩, True.intro⟩, step351222⟩, True.intro⟩
  decide +kernel

theorem step171115 : Forces 13 101 12 [1,2,9,0,7,8,10,6,0,5,0,4] [] Required := by
  refine advance 0 3 ?_ step258662
  decide +kernel

theorem step105885 : Forces 13 101 11 [1,2,9,0,7,8,10,6,0,5,0,4] [] Required := by
  refine advance 1 3 ?_ step171115
  decide +kernel

theorem step105886 : Forces 13 101 11 [1,2,9,0,7,8,0,6,10,5,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step105887 : Forces 13 101 11 [1,2,9,0,7,8,0,6,0,5,10,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54775 : Forces 13 101 10 [1,2,9,0,7,8,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105884⟩, True.intro⟩, True.intro⟩, step105885⟩, True.intro⟩, step105886⟩, True.intro⟩, step105887⟩, True.intro⟩
  decide +kernel

theorem step54776 : Forces 13 101 10 [1,2,0,9,7,8,0,6,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step54777 : Forces 13 101 10 [1,2,0,0,7,8,9,6,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step54778 : Forces 13 101 10 [1,2,0,0,7,8,0,6,9,5,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105888 : Forces 13 101 11 [1,2,0,0,7,8,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105889 : Forces 13 101 11 [1,2,10,0,7,8,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step171116 : Forces 13 101 12 [1,2,0,10,7,8,0,6,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171117 : Forces 13 101 12 [1,2,11,10,7,8,0,6,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step171118 : Forces 13 101 12 [1,2,0,10,7,8,11,6,0,5,9,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171119 : Forces 13 101 12 [1,2,0,10,7,8,0,6,11,5,9,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step105890 : Forces 13 101 11 [1,2,0,10,7,8,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step171116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171118⟩, True.intro⟩, step171119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105891 : Forces 13 101 11 [1,2,0,0,7,8,10,6,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step105892 : Forces 13 101 11 [1,2,0,0,7,8,0,6,10,5,9,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54779 : Forces 13 101 10 [1,2,0,0,7,8,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step105888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105889⟩, step105890⟩, True.intro⟩, True.intro⟩, step105891⟩, True.intro⟩, step105892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24401 : Forces 13 101 9 [1,2,0,0,7,8,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54775⟩, step54776⟩, True.intro⟩, True.intro⟩, step54777⟩, True.intro⟩, step54778⟩, True.intro⟩, step54779⟩, True.intro⟩
  decide +kernel

theorem step54780 : Forces 13 101 10 [1,2,0,0,7,0,8,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105893 : Forces 13 101 11 [1,2,9,0,7,0,8,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step105894 : Forces 13 101 11 [1,2,9,10,7,0,8,6,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step105895 : Forces 13 101 11 [1,2,9,0,7,10,8,6,0,5,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step105896 : Forces 13 101 11 [1,2,9,0,7,0,8,6,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step105897 : Forces 13 101 11 [1,2,9,0,7,0,8,6,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step54781 : Forces 13 101 10 [1,2,9,0,7,0,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105894⟩, True.intro⟩, step105895⟩, True.intro⟩, True.intro⟩, step105896⟩, True.intro⟩, step105897⟩, True.intro⟩
  decide +kernel

theorem step54782 : Forces 13 101 10 [1,2,0,9,7,0,8,6,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105898 : Forces 13 101 11 [1,2,0,0,7,9,8,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step105899 : Forces 13 101 11 [1,2,10,0,7,9,8,6,0,5,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step105900 : Forces 13 101 11 [1,2,0,10,7,9,8,6,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step105901 : Forces 13 101 11 [1,2,0,0,7,9,8,6,10,5,0,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step105902 : Forces 13 101 11 [1,2,0,0,7,9,8,6,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step54783 : Forces 13 101 10 [1,2,0,0,7,9,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105899⟩, step105900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105901⟩, True.intro⟩, step105902⟩, True.intro⟩
  decide +kernel

theorem step54784 : Forces 13 101 10 [1,2,0,0,7,0,8,6,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step54785 : Forces 13 101 10 [1,2,0,0,7,0,8,6,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step24402 : Forces 13 101 9 [1,2,0,0,7,0,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54781⟩, step54782⟩, True.intro⟩, step54783⟩, True.intro⟩, True.intro⟩, step54784⟩, True.intro⟩, step54785⟩, True.intro⟩
  decide +kernel

theorem step24403 : Forces 13 101 9 [1,2,0,0,7,0,0,6,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step54786 : Forces 13 101 10 [1,2,0,0,7,0,0,6,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step54787 : Forces 13 101 10 [1,2,9,0,7,0,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105903 : Forces 13 101 11 [1,2,0,9,7,0,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105904 : Forces 13 101 11 [1,2,10,9,7,0,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105905 : Forces 13 101 11 [1,2,0,9,7,10,0,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105906 : Forces 13 101 11 [1,2,0,9,7,0,10,6,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105907 : Forces 13 101 11 [1,2,0,9,7,0,0,6,10,5,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step54788 : Forces 13 101 10 [1,2,0,9,7,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105904⟩, True.intro⟩, True.intro⟩, step105905⟩, step105906⟩, True.intro⟩, step105907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105908 : Forces 13 101 11 [1,2,0,0,7,9,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105909 : Forces 13 101 11 [1,2,10,0,7,9,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105910 : Forces 13 101 11 [1,2,0,10,7,9,0,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step105911 : Forces 13 101 11 [1,2,0,0,7,9,10,6,0,5,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105912 : Forces 13 101 11 [1,2,0,0,7,9,0,6,10,5,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step54789 : Forces 13 101 10 [1,2,0,0,7,9,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105909⟩, step105910⟩, True.intro⟩, True.intro⟩, step105911⟩, True.intro⟩, step105912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105913 : Forces 13 101 11 [1,2,0,0,7,0,9,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105914 : Forces 13 101 11 [1,2,10,0,7,0,9,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105915 : Forces 13 101 11 [1,2,0,10,7,0,9,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step105916 : Forces 13 101 11 [1,2,0,0,7,10,9,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105917 : Forces 13 101 11 [1,2,0,0,7,0,9,6,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54790 : Forces 13 101 10 [1,2,0,0,7,0,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105914⟩, step105915⟩, True.intro⟩, step105916⟩, True.intro⟩, True.intro⟩, step105917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54791 : Forces 13 101 10 [1,2,0,0,7,0,0,6,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24404 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step54786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54787⟩, step54788⟩, True.intro⟩, step54789⟩, step54790⟩, True.intro⟩, step54791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11024 : Forces 13 101 8 [1,2,0,0,7,0,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step24398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24399⟩, step24400⟩, True.intro⟩, step24401⟩, step24402⟩, True.intro⟩, step24403⟩, True.intro⟩, step24404⟩, True.intro⟩
  decide +kernel

theorem step24405 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24406 : Forces 13 101 9 [1,2,8,0,0,7,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(381,p 0x64c5a8c98941524e62268c41862083102),(762,p 0x64c5a8a94941120e61e58841842082102),(190,p 0x64c5a8a94941120e61a58841842082102),(667,p 0x64c5a8a9294111ce61a2108),(476,p 0xb5ac294a)] ?_
  decide +kernel

theorem step54792 : Forces 13 101 10 [1,2,0,8,0,7,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54793 : Forces 13 101 10 [1,2,9,8,0,7,0,6,0,5,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step54794 : Forces 13 101 10 [1,2,0,8,9,7,0,6,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step105918 : Forces 13 101 11 [1,2,0,8,0,7,9,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105919 : Forces 13 101 11 [1,2,10,8,0,7,9,6,0,5,0,4] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8c98940a49c88e520528c2944),(588,p 0xc98b51729281e3148),(589,p 0x3262d429291a2948)] ?_
  decide +kernel

theorem step105920 : Forces 13 101 11 [1,2,0,8,10,7,9,6,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105921 : Forces 13 101 11 [1,2,0,8,0,7,9,6,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105922 : Forces 13 101 11 [1,2,0,8,0,7,9,6,0,5,10,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54795 : Forces 13 101 10 [1,2,0,8,0,7,9,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105919⟩, True.intro⟩, step105920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105921⟩, True.intro⟩, step105922⟩, True.intro⟩
  decide +kernel

theorem step54796 : Forces 13 101 10 [1,2,0,8,0,7,0,6,9,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step105923 : Forces 13 101 11 [1,2,0,8,0,7,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105924 : Forces 13 101 11 [1,2,10,8,0,7,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105925 : Forces 13 101 11 [1,2,0,8,10,7,0,6,0,5,9,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step171120 : Forces 13 101 12 [1,2,0,8,0,7,10,6,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171121 : Forces 13 101 12 [1,2,11,8,0,7,10,6,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step171122 : Forces 13 101 12 [1,2,0,8,11,7,10,6,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step171123 : Forces 13 101 12 [1,2,0,8,0,7,10,6,11,5,9,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step105926 : Forces 13 101 11 [1,2,0,8,0,7,10,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step171120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171121⟩, True.intro⟩, step171122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105927 : Forces 13 101 11 [1,2,0,8,0,7,0,6,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54797 : Forces 13 101 10 [1,2,0,8,0,7,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step105923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105924⟩, True.intro⟩, step105925⟩, True.intro⟩, step105926⟩, True.intro⟩, step105927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24407 : Forces 13 101 9 [1,2,0,8,0,7,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54793⟩, True.intro⟩, step54794⟩, True.intro⟩, step54795⟩, True.intro⟩, step54796⟩, True.intro⟩, step54797⟩, True.intro⟩
  decide +kernel

theorem step54798 : Forces 13 101 10 [1,2,0,0,8,7,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105928 : Forces 13 101 11 [1,2,9,0,8,7,0,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step105929 : Forces 13 101 11 [1,2,9,10,8,7,0,6,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step105930 : Forces 13 101 11 [1,2,9,0,8,7,10,6,0,5,0,4] [] Required := by
  refine priced 101 [(6,p 0x19316a326250292714930949488c41862083102),(2,p 0x3262d454a4a02108),(15,p 0xc96b5094a42108)] ?_
  decide +kernel

theorem step105931 : Forces 13 101 11 [1,2,9,0,8,7,0,6,10,5,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step105932 : Forces 13 101 11 [1,2,9,0,8,7,0,6,0,5,10,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54799 : Forces 13 101 10 [1,2,9,0,8,7,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105929⟩, True.intro⟩, True.intro⟩, step105930⟩, True.intro⟩, step105931⟩, True.intro⟩, step105932⟩, True.intro⟩
  decide +kernel

theorem step54800 : Forces 13 101 10 [1,2,0,9,8,7,0,6,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step54801 : Forces 13 101 10 [1,2,0,0,8,7,9,6,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step54802 : Forces 13 101 10 [1,2,0,0,8,7,0,6,9,5,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step105933 : Forces 13 101 11 [1,2,0,0,8,7,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105934 : Forces 13 101 11 [1,2,10,0,8,7,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105935 : Forces 13 101 11 [1,2,0,10,8,7,0,6,0,5,9,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step171124 : Forces 13 101 12 [1,2,0,0,8,7,10,6,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step171125 : Forces 13 101 12 [1,2,11,0,8,7,10,6,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step258663 : Forces 13 101 13 [1,2,0,11,8,7,10,6,0,5,9,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step258664 : Forces 13 101 13 [1,2,12,11,8,7,10,6,0,5,9,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step258665 : Forces 13 101 13 [1,2,0,11,8,7,10,6,12,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step171126 : Forces 13 101 12 [1,2,0,11,8,7,10,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step258663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171127 : Forces 13 101 12 [1,2,0,0,8,7,10,6,11,5,9,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step105936 : Forces 13 101 11 [1,2,0,0,8,7,10,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step171124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171125⟩, step171126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105937 : Forces 13 101 11 [1,2,0,0,8,7,0,6,10,5,9,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54803 : Forces 13 101 10 [1,2,0,0,8,7,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step105933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105934⟩, step105935⟩, True.intro⟩, True.intro⟩, step105936⟩, True.intro⟩, step105937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24408 : Forces 13 101 9 [1,2,0,0,8,7,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54799⟩, step54800⟩, True.intro⟩, True.intro⟩, step54801⟩, True.intro⟩, step54802⟩, True.intro⟩, step54803⟩, True.intro⟩
  decide +kernel

theorem step54804 : Forces 13 101 10 [1,2,0,0,0,7,8,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step54805 : Forces 13 101 10 [1,2,9,0,0,7,8,6,0,5,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step105938 : Forces 13 101 11 [1,2,0,9,0,7,8,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105939 : Forces 13 101 11 [1,2,10,9,0,7,8,6,0,5,0,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step105940 : Forces 13 101 11 [1,2,0,9,10,7,8,6,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105941 : Forces 13 101 11 [1,2,0,9,0,7,8,6,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105942 : Forces 13 101 11 [1,2,0,9,0,7,8,6,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step54806 : Forces 13 101 10 [1,2,0,9,0,7,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105939⟩, True.intro⟩, step105940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105941⟩, True.intro⟩, step105942⟩, True.intro⟩
  decide +kernel

theorem step105943 : Forces 13 101 11 [1,2,0,0,9,7,8,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step105944 : Forces 13 101 11 [1,2,10,0,9,7,8,6,0,5,0,4] [] Required := by
  refine priced 101 [(6,p 0x19316a326250292714930949488c41862083102),(2,p 0x3262d454a4a02108),(15,p 0xc96b5094a42108)] ?_
  decide +kernel

theorem step105945 : Forces 13 101 11 [1,2,0,10,9,7,8,6,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105946 : Forces 13 101 11 [1,2,0,0,9,7,8,6,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105947 : Forces 13 101 11 [1,2,0,0,9,7,8,6,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step54807 : Forces 13 101 10 [1,2,0,0,9,7,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105944⟩, step105945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105946⟩, True.intro⟩, step105947⟩, True.intro⟩
  decide +kernel

theorem step54808 : Forces 13 101 10 [1,2,0,0,0,7,8,6,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step54809 : Forces 13 101 10 [1,2,0,0,0,7,8,6,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step24409 : Forces 13 101 9 [1,2,0,0,0,7,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54805⟩, step54806⟩, step54807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54808⟩, True.intro⟩, step54809⟩, True.intro⟩
  decide +kernel

theorem step24410 : Forces 13 101 9 [1,2,0,0,0,7,0,6,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54810 : Forces 13 101 10 [1,2,0,0,0,7,0,6,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54811 : Forces 13 101 10 [1,2,9,0,0,7,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105948 : Forces 13 101 11 [1,2,0,9,0,7,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105949 : Forces 13 101 11 [1,2,10,9,0,7,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105950 : Forces 13 101 11 [1,2,0,9,10,7,0,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105951 : Forces 13 101 11 [1,2,0,9,0,7,10,6,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105952 : Forces 13 101 11 [1,2,0,9,0,7,0,6,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54812 : Forces 13 101 10 [1,2,0,9,0,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105949⟩, True.intro⟩, step105950⟩, True.intro⟩, step105951⟩, True.intro⟩, step105952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105953 : Forces 13 101 11 [1,2,0,0,9,7,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105954 : Forces 13 101 11 [1,2,10,0,9,7,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171128 : Forces 13 101 12 [1,2,0,10,9,7,0,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171129 : Forces 13 101 12 [1,2,11,10,9,7,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171130 : Forces 13 101 12 [1,2,0,10,9,7,11,6,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step171131 : Forces 13 101 12 [1,2,0,10,9,7,0,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step105955 : Forces 13 101 11 [1,2,0,10,9,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step171128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171130⟩, True.intro⟩, step171131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105956 : Forces 13 101 11 [1,2,0,0,9,7,10,6,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105957 : Forces 13 101 11 [1,2,0,0,9,7,0,6,10,5,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step54813 : Forces 13 101 10 [1,2,0,0,9,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105954⟩, step105955⟩, True.intro⟩, True.intro⟩, step105956⟩, True.intro⟩, step105957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105958 : Forces 13 101 11 [1,2,0,0,0,7,9,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step105959 : Forces 13 101 11 [1,2,10,0,0,7,9,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171132 : Forces 13 101 12 [1,2,0,10,0,7,9,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171133 : Forces 13 101 12 [1,2,11,10,0,7,9,6,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step404938 : Forces 13 101 15 [1,2,0,10,11,7,9,6,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404939 : Forces 13 101 15 [1,2,14,10,11,7,9,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404940 : Forces 13 101 15 [1,2,0,10,11,7,9,6,14,5,8,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step351223 : Forces 13 101 14 [1,2,0,10,11,7,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step404938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258666 : Forces 13 101 13 [1,2,0,10,11,7,9,6,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351223
  decide +kernel

theorem step171134 : Forces 13 101 12 [1,2,0,10,11,7,9,6,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258666
  decide +kernel

theorem step171135 : Forces 13 101 12 [1,2,0,10,0,7,9,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step105960 : Forces 13 101 11 [1,2,0,10,0,7,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step171132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171133⟩, True.intro⟩, step171134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105961 : Forces 13 101 11 [1,2,0,0,10,7,9,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105962 : Forces 13 101 11 [1,2,0,0,0,7,9,6,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54814 : Forces 13 101 10 [1,2,0,0,0,7,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105959⟩, step105960⟩, step105961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54815 : Forces 13 101 10 [1,2,0,0,0,7,0,6,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24411 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step54810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54811⟩, step54812⟩, step54813⟩, True.intro⟩, step54814⟩, True.intro⟩, step54815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11025 : Forces 13 101 8 [1,2,0,0,0,7,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step24405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24406⟩, step24407⟩, step24408⟩, True.intro⟩, step24409⟩, True.intro⟩, step24410⟩, True.intro⟩, step24411⟩, True.intro⟩
  decide +kernel

theorem step24412 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step24413 : Forces 13 101 9 [1,2,8,0,0,0,7,6,0,5,0,4] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c96940a49c8a268a41852082902),(1290,p 0x64c5a8a94940949c89e58841842082102),(645,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step54816 : Forces 13 101 10 [1,2,0,8,0,0,7,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step54817 : Forces 13 101 10 [1,2,9,8,0,0,7,6,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step54818 : Forces 13 101 10 [1,2,0,8,9,0,7,6,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105963 : Forces 13 101 11 [1,2,0,8,0,9,7,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105964 : Forces 13 101 11 [1,2,10,8,0,9,7,6,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step105965 : Forces 13 101 11 [1,2,0,8,10,9,7,6,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105966 : Forces 13 101 11 [1,2,0,8,0,9,7,6,10,5,0,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step171136 : Forces 13 101 12 [1,2,0,8,0,9,7,6,0,5,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171137 : Forces 13 101 12 [1,2,11,8,0,9,7,6,0,5,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step171138 : Forces 13 101 12 [1,2,0,8,11,9,7,6,0,5,10,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step171139 : Forces 13 101 12 [1,2,0,8,0,9,7,6,11,5,10,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105967 : Forces 13 101 11 [1,2,0,8,0,9,7,6,0,5,10,4] [] Required := by
  refine splitGap ?_ step171136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171137⟩, True.intro⟩, step171138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54819 : Forces 13 101 10 [1,2,0,8,0,9,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105964⟩, True.intro⟩, step105965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105966⟩, True.intro⟩, step105967⟩, True.intro⟩
  decide +kernel

theorem step54820 : Forces 13 101 10 [1,2,0,8,0,0,7,6,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step54821 : Forces 13 101 10 [1,2,0,8,0,0,7,6,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24414 : Forces 13 101 9 [1,2,0,8,0,0,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54817⟩, True.intro⟩, step54818⟩, step54819⟩, True.intro⟩, True.intro⟩, step54820⟩, True.intro⟩, step54821⟩, True.intro⟩
  decide +kernel

theorem step54822 : Forces 13 101 10 [1,2,0,0,8,0,7,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step54823 : Forces 13 101 10 [1,2,9,0,8,0,7,6,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54824 : Forces 13 101 10 [1,2,0,9,8,0,7,6,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105968 : Forces 13 101 11 [1,2,0,0,8,9,7,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step105969 : Forces 13 101 11 [1,2,10,0,8,9,7,6,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step105970 : Forces 13 101 11 [1,2,0,10,8,9,7,6,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105971 : Forces 13 101 11 [1,2,0,0,8,9,7,6,10,5,0,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step171140 : Forces 13 101 12 [1,2,0,0,8,9,7,6,0,5,10,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step171141 : Forces 13 101 12 [1,2,11,0,8,9,7,6,0,5,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step171142 : Forces 13 101 12 [1,2,0,11,8,9,7,6,0,5,10,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step171143 : Forces 13 101 12 [1,2,0,0,8,9,7,6,11,5,10,4] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step105972 : Forces 13 101 11 [1,2,0,0,8,9,7,6,0,5,10,4] [] Required := by
  refine splitGap ?_ step171140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171141⟩, step171142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54825 : Forces 13 101 10 [1,2,0,0,8,9,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105969⟩, step105970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105971⟩, True.intro⟩, step105972⟩, True.intro⟩
  decide +kernel

theorem step54826 : Forces 13 101 10 [1,2,0,0,8,0,7,6,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54827 : Forces 13 101 10 [1,2,0,0,8,0,7,6,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24415 : Forces 13 101 9 [1,2,0,0,8,0,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54823⟩, step54824⟩, True.intro⟩, step54825⟩, True.intro⟩, True.intro⟩, step54826⟩, True.intro⟩, step54827⟩, True.intro⟩
  decide +kernel

theorem step54828 : Forces 13 101 10 [1,2,0,0,0,8,7,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step54829 : Forces 13 101 10 [1,2,9,0,0,8,7,6,0,5,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step105973 : Forces 13 101 11 [1,2,0,9,0,8,7,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105974 : Forces 13 101 11 [1,2,10,9,0,8,7,6,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step105975 : Forces 13 101 11 [1,2,0,9,10,8,7,6,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105976 : Forces 13 101 11 [1,2,0,9,0,8,7,6,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105977 : Forces 13 101 11 [1,2,0,9,0,8,7,6,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54830 : Forces 13 101 10 [1,2,0,9,0,8,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105974⟩, True.intro⟩, step105975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105976⟩, True.intro⟩, step105977⟩, True.intro⟩
  decide +kernel

theorem step105978 : Forces 13 101 11 [1,2,0,0,9,8,7,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step105979 : Forces 13 101 11 [1,2,10,0,9,8,7,6,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step105980 : Forces 13 101 11 [1,2,0,10,9,8,7,6,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105981 : Forces 13 101 11 [1,2,0,0,9,8,7,6,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105982 : Forces 13 101 11 [1,2,0,0,9,8,7,6,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54831 : Forces 13 101 10 [1,2,0,0,9,8,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105979⟩, step105980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105981⟩, True.intro⟩, step105982⟩, True.intro⟩
  decide +kernel

theorem step54832 : Forces 13 101 10 [1,2,0,0,0,8,7,6,9,5,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step54833 : Forces 13 101 10 [1,2,0,0,0,8,7,6,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24416 : Forces 13 101 9 [1,2,0,0,0,8,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54829⟩, step54830⟩, step54831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54832⟩, True.intro⟩, step54833⟩, True.intro⟩
  decide +kernel

theorem step24417 : Forces 13 101 9 [1,2,0,0,0,0,7,6,8,5,0,4] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step24418 : Forces 13 101 9 [1,2,0,0,0,0,7,6,0,5,8,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step11026 : Forces 13 101 8 [1,2,0,0,0,0,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step24412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24413⟩, step24414⟩, step24415⟩, step24416⟩, True.intro⟩, True.intro⟩, step24417⟩, True.intro⟩, step24418⟩, True.intro⟩
  decide +kernel

theorem step11027 : Forces 13 101 8 [1,2,0,0,0,0,0,6,7,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
