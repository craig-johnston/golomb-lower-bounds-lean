import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step131644 : Forces 13 101 11 [1,3,0,0,6,0,0,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step206913 : Forces 13 101 12 [1,3,10,0,6,0,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step206914 : Forces 13 101 12 [1,3,10,11,6,0,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step206915 : Forces 13 101 12 [1,3,10,0,6,11,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step298455 : Forces 13 101 13 [1,3,10,0,6,0,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298456 : Forces 13 101 13 [1,3,10,12,6,0,11,9,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step437677 : Forces 13 101 16 [1,3,10,0,6,12,11,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437678 : Forces 13 101 16 [1,3,10,15,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step437679 : Forces 13 101 16 [1,3,10,0,6,12,11,9,8,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step416872 : Forces 13 101 15 [1,3,10,0,6,12,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step437677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374790 : Forces 13 101 14 [1,3,10,0,6,12,11,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416872
  decide +kernel

theorem step298457 : Forces 13 101 13 [1,3,10,0,6,12,11,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374790
  decide +kernel

theorem step298458 : Forces 13 101 13 [1,3,10,0,6,0,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206916 : Forces 13 101 12 [1,3,10,0,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step298455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298456⟩, True.intro⟩, step298457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206917 : Forces 13 101 12 [1,3,10,0,6,0,0,9,8,11,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1344731468a41852082902),(2500,p 0x113463142108)] ?_
  decide +kernel

theorem step131645 : Forces 13 101 11 [1,3,10,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step206913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206914⟩, True.intro⟩, step206915⟩, step206916⟩, True.intro⟩, True.intro⟩, step206917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206918 : Forces 13 101 12 [1,3,0,10,6,0,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step298459 : Forces 13 101 13 [1,3,11,10,6,0,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step374791 : Forces 13 101 14 [1,3,11,10,6,12,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step374792 : Forces 13 101 14 [1,3,11,10,6,12,13,9,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step374793 : Forces 13 101 14 [1,3,11,10,6,12,0,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step298460 : Forces 13 101 13 [1,3,11,10,6,12,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step374791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374792⟩, True.intro⟩, True.intro⟩, step374793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298461 : Forces 13 101 13 [1,3,11,10,6,0,12,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step298462 : Forces 13 101 13 [1,3,11,10,6,0,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206919 : Forces 13 101 12 [1,3,11,10,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step298459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298460⟩, step298461⟩, True.intro⟩, True.intro⟩, step298462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206920 : Forces 13 101 12 [1,3,0,10,6,11,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step298463 : Forces 13 101 13 [1,3,0,10,6,0,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298464 : Forces 13 101 13 [1,3,12,10,6,0,11,9,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298465 : Forces 13 101 13 [1,3,0,10,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298466 : Forces 13 101 13 [1,3,0,10,6,0,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206921 : Forces 13 101 12 [1,3,0,10,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step298463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298464⟩, True.intro⟩, True.intro⟩, step298465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206922 : Forces 13 101 12 [1,3,0,10,6,0,0,9,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131646 : Forces 13 101 11 [1,3,0,10,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step206918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206919⟩, True.intro⟩, True.intro⟩, step206920⟩, step206921⟩, True.intro⟩, True.intro⟩, step206922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206923 : Forces 13 101 12 [1,3,0,0,6,10,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step298467 : Forces 13 101 13 [1,3,11,0,6,10,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step374794 : Forces 13 101 14 [1,3,11,12,6,10,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step374795 : Forces 13 101 14 [1,3,11,12,6,10,13,9,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step374796 : Forces 13 101 14 [1,3,11,12,6,10,0,9,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298468 : Forces 13 101 13 [1,3,11,12,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step374794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374795⟩, True.intro⟩, True.intro⟩, step374796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374797 : Forces 13 101 14 [1,3,11,0,6,10,12,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374798 : Forces 13 101 14 [1,3,11,13,6,10,12,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374799 : Forces 13 101 14 [1,3,11,0,6,10,12,9,8,13,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step298469 : Forces 13 101 13 [1,3,11,0,6,10,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step374797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298470 : Forces 13 101 13 [1,3,11,0,6,10,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206924 : Forces 13 101 12 [1,3,11,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step298467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298468⟩, True.intro⟩, True.intro⟩, step298469⟩, True.intro⟩, True.intro⟩, step298470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206925 : Forces 13 101 12 [1,3,0,11,6,10,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step298471 : Forces 13 101 13 [1,3,0,0,6,10,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298472 : Forces 13 101 13 [1,3,12,0,6,10,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step298473 : Forces 13 101 13 [1,3,0,12,6,10,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298474 : Forces 13 101 13 [1,3,0,0,6,10,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206926 : Forces 13 101 12 [1,3,0,0,6,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step298471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298472⟩, step298473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206927 : Forces 13 101 12 [1,3,0,0,6,10,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131647 : Forces 13 101 11 [1,3,0,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step206923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206924⟩, step206925⟩, True.intro⟩, True.intro⟩, step206926⟩, True.intro⟩, True.intro⟩, step206927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206928 : Forces 13 101 12 [1,3,0,0,6,0,10,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step298475 : Forces 13 101 13 [1,3,11,0,6,0,10,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298476 : Forces 13 101 13 [1,3,11,12,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step374800 : Forces 13 101 14 [1,3,11,0,6,12,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374801 : Forces 13 101 14 [1,3,11,13,6,12,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step374802 : Forces 13 101 14 [1,3,11,0,6,12,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step298477 : Forces 13 101 13 [1,3,11,0,6,12,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step374800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298478 : Forces 13 101 13 [1,3,11,0,6,0,10,9,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206929 : Forces 13 101 12 [1,3,11,0,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step298475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298476⟩, True.intro⟩, step298477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206930 : Forces 13 101 12 [1,3,0,11,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step206931 : Forces 13 101 12 [1,3,0,0,6,11,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step206932 : Forces 13 101 12 [1,3,0,0,6,0,10,9,8,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131648 : Forces 13 101 11 [1,3,0,0,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step206928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206929⟩, step206930⟩, True.intro⟩, step206931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131649 : Forces 13 101 11 [1,3,0,0,6,0,0,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72535 : Forces 13 101 10 [1,3,0,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step131644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131645⟩, step131646⟩, True.intro⟩, step131647⟩, step131648⟩, True.intro⟩, True.intro⟩, step131649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131650 : Forces 13 101 11 [1,3,0,0,6,0,0,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step131651 : Forces 13 101 11 [1,3,10,0,6,0,0,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step131652 : Forces 13 101 11 [1,3,0,10,6,0,0,0,8,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step131653 : Forces 13 101 11 [1,3,0,0,6,10,0,0,8,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step206933 : Forces 13 101 12 [1,3,0,0,6,0,10,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206934 : Forces 13 101 12 [1,3,11,0,6,0,10,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step206935 : Forces 13 101 12 [1,3,0,11,6,0,10,0,8,9,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206936 : Forces 13 101 12 [1,3,0,0,6,11,10,0,8,9,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step298479 : Forces 13 101 13 [1,3,0,0,6,0,10,11,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298480 : Forces 13 101 13 [1,3,12,0,6,0,10,11,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374803 : Forces 13 101 14 [1,3,0,12,6,0,10,11,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374804 : Forces 13 101 14 [1,3,13,12,6,0,10,11,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374805 : Forces 13 101 14 [1,3,0,12,6,13,10,11,8,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step298481 : Forces 13 101 13 [1,3,0,12,6,0,10,11,8,9,5,2] [] Required := by
  refine splitGap ?_ step374803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374804⟩, True.intro⟩, True.intro⟩, step374805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298482 : Forces 13 101 13 [1,3,0,0,6,12,10,11,8,9,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step206937 : Forces 13 101 12 [1,3,0,0,6,0,10,11,8,9,5,2] [] Required := by
  refine splitGap ?_ step298479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298480⟩, step298481⟩, True.intro⟩, step298482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131654 : Forces 13 101 11 [1,3,0,0,6,0,10,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step206933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206934⟩, step206935⟩, True.intro⟩, step206936⟩, True.intro⟩, step206937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206938 : Forces 13 101 12 [1,3,0,0,6,0,0,10,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step206939 : Forces 13 101 12 [1,3,11,0,6,0,0,10,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step206940 : Forces 13 101 12 [1,3,0,11,6,0,0,10,8,9,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206941 : Forces 13 101 12 [1,3,0,0,6,11,0,10,8,9,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step298483 : Forces 13 101 13 [1,3,0,0,6,0,11,10,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298484 : Forces 13 101 13 [1,3,12,0,6,0,11,10,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298485 : Forces 13 101 13 [1,3,0,12,6,0,11,10,8,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step298486 : Forces 13 101 13 [1,3,0,0,6,12,11,10,8,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step206942 : Forces 13 101 12 [1,3,0,0,6,0,11,10,8,9,5,2] [] Required := by
  refine splitGap ?_ step298483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298484⟩, step298485⟩, True.intro⟩, step298486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131655 : Forces 13 101 11 [1,3,0,0,6,0,0,10,8,9,5,2] [] Required := by
  refine splitGap ?_ step206938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206939⟩, step206940⟩, True.intro⟩, step206941⟩, step206942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72536 : Forces 13 101 10 [1,3,0,0,6,0,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step131650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131651⟩, step131652⟩, True.intro⟩, step131653⟩, step131654⟩, step131655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72537 : Forces 13 101 10 [1,3,0,0,6,0,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step72538 : Forces 13 101 10 [1,3,9,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72539 : Forces 13 101 10 [1,3,0,9,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step72540 : Forces 13 101 10 [1,3,0,0,6,9,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step131656 : Forces 13 101 11 [1,3,0,0,6,0,9,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131657 : Forces 13 101 11 [1,3,10,0,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step206943 : Forces 13 101 12 [1,3,0,10,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206944 : Forces 13 101 12 [1,3,11,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298487 : Forces 13 101 13 [1,3,0,10,6,11,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step298488 : Forces 13 101 13 [1,3,12,10,6,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416873 : Forces 13 101 15 [1,3,0,10,6,11,9,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416874 : Forces 13 101 15 [1,3,14,10,6,11,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step416875 : Forces 13 101 15 [1,3,0,10,6,11,9,12,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step374806 : Forces 13 101 14 [1,3,0,10,6,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step416873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298489 : Forces 13 101 13 [1,3,0,10,6,11,9,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374806
  decide +kernel

theorem step298490 : Forces 13 101 13 [1,3,0,10,6,11,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206945 : Forces 13 101 12 [1,3,0,10,6,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step298487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298489⟩, step298490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298491 : Forces 13 101 13 [1,3,0,10,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298492 : Forces 13 101 13 [1,3,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416876 : Forces 13 101 15 [1,3,0,10,6,12,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416877 : Forces 13 101 15 [1,3,14,10,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step416878 : Forces 13 101 15 [1,3,0,10,6,12,9,11,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step374807 : Forces 13 101 14 [1,3,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step416876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298493 : Forces 13 101 13 [1,3,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374807
  decide +kernel

theorem step298494 : Forces 13 101 13 [1,3,0,10,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206946 : Forces 13 101 12 [1,3,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step298491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298492⟩, True.intro⟩, True.intro⟩, step298493⟩, True.intro⟩, True.intro⟩, step298494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298495 : Forces 13 101 13 [1,3,0,10,6,0,9,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step298496 : Forces 13 101 13 [1,3,12,10,6,0,9,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416879 : Forces 13 101 15 [1,3,0,10,6,12,9,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step416880 : Forces 13 101 15 [1,3,14,10,6,12,9,0,11,8,5,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step449747 : Forces 13 101 18 [1,3,0,10,6,12,9,14,11,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449748 : Forces 13 101 18 [1,3,17,10,6,12,9,14,11,8,5,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step446228 : Forces 13 101 17 [1,3,0,10,6,12,9,14,11,8,5,2] [] Required := by
  refine splitGap ?_ step449747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437680 : Forces 13 101 16 [1,3,0,10,6,12,9,14,11,8,5,2] [] Required := by
  refine advance 3 5 ?_ step446228
  decide +kernel

theorem step416881 : Forces 13 101 15 [1,3,0,10,6,12,9,14,11,8,5,2] [] Required := by
  refine advance 9 12 ?_ step437680
  decide +kernel

theorem step374808 : Forces 13 101 14 [1,3,0,10,6,12,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step416879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298497 : Forces 13 101 13 [1,3,0,10,6,12,9,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374808
  decide +kernel

theorem step416882 : Forces 13 101 15 [1,3,0,10,6,0,9,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416883 : Forces 13 101 15 [1,3,14,10,6,0,9,12,11,8,5,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step416884 : Forces 13 101 15 [1,3,0,10,6,14,9,12,11,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step374809 : Forces 13 101 14 [1,3,0,10,6,0,9,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step416882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416883⟩, True.intro⟩, True.intro⟩, step416884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298498 : Forces 13 101 13 [1,3,0,10,6,0,9,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374809
  decide +kernel

theorem step206947 : Forces 13 101 12 [1,3,0,10,6,0,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step298495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298496⟩, True.intro⟩, True.intro⟩, step298497⟩, True.intro⟩, step298498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131658 : Forces 13 101 11 [1,3,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step206943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206944⟩, True.intro⟩, True.intro⟩, step206945⟩, True.intro⟩, step206946⟩, step206947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206948 : Forces 13 101 12 [1,3,0,0,6,10,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step206949 : Forces 13 101 12 [1,3,11,0,6,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298499 : Forces 13 101 13 [1,3,0,11,6,10,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step298500 : Forces 13 101 13 [1,3,12,11,6,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416885 : Forces 13 101 15 [1,3,0,11,6,10,9,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416886 : Forces 13 101 15 [1,3,14,11,6,10,9,12,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416887 : Forces 13 101 15 [1,3,0,11,6,10,9,12,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step374810 : Forces 13 101 14 [1,3,0,11,6,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step416885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298501 : Forces 13 101 13 [1,3,0,11,6,10,9,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374810
  decide +kernel

theorem step298502 : Forces 13 101 13 [1,3,0,11,6,10,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206950 : Forces 13 101 12 [1,3,0,11,6,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step298499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298501⟩, step298502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298503 : Forces 13 101 13 [1,3,0,0,6,10,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298504 : Forces 13 101 13 [1,3,12,0,6,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416888 : Forces 13 101 15 [1,3,0,12,6,10,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416889 : Forces 13 101 15 [1,3,14,12,6,10,9,11,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step416890 : Forces 13 101 15 [1,3,0,12,6,10,9,11,14,8,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step374811 : Forces 13 101 14 [1,3,0,12,6,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step416888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298505 : Forces 13 101 13 [1,3,0,12,6,10,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374811
  decide +kernel

theorem step298506 : Forces 13 101 13 [1,3,0,0,6,10,9,11,12,8,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step206951 : Forces 13 101 12 [1,3,0,0,6,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step298503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298504⟩, step298505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206952 : Forces 13 101 12 [1,3,0,0,6,10,9,0,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131659 : Forces 13 101 11 [1,3,0,0,6,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step206948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206949⟩, step206950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206951⟩, step206952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206953 : Forces 13 101 12 [1,3,0,0,6,0,9,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step206954 : Forces 13 101 12 [1,3,11,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298507 : Forces 13 101 13 [1,3,0,11,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298508 : Forces 13 101 13 [1,3,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416891 : Forces 13 101 15 [1,3,0,11,6,12,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416892 : Forces 13 101 15 [1,3,14,11,6,12,9,10,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416893 : Forces 13 101 15 [1,3,0,11,6,12,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374812 : Forces 13 101 14 [1,3,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step416891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298509 : Forces 13 101 13 [1,3,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374812
  decide +kernel

theorem step416894 : Forces 13 101 15 [1,3,0,11,6,0,9,10,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416895 : Forces 13 101 15 [1,3,14,11,6,0,9,10,12,8,5,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step416896 : Forces 13 101 15 [1,3,0,11,6,14,9,10,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step374813 : Forces 13 101 14 [1,3,0,11,6,0,9,10,12,8,5,2] [] Required := by
  refine splitGap ?_ step416894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416895⟩, True.intro⟩, True.intro⟩, step416896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298510 : Forces 13 101 13 [1,3,0,11,6,0,9,10,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374813
  decide +kernel

theorem step206955 : Forces 13 101 12 [1,3,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step298507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298508⟩, True.intro⟩, True.intro⟩, step298509⟩, True.intro⟩, True.intro⟩, step298510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298511 : Forces 13 101 13 [1,3,0,0,6,11,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298512 : Forces 13 101 13 [1,3,12,0,6,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416897 : Forces 13 101 15 [1,3,0,12,6,11,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416898 : Forces 13 101 15 [1,3,14,12,6,11,9,10,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step416899 : Forces 13 101 15 [1,3,0,12,6,11,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374814 : Forces 13 101 14 [1,3,0,12,6,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step416897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298513 : Forces 13 101 13 [1,3,0,12,6,11,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374814
  decide +kernel

theorem step298514 : Forces 13 101 13 [1,3,0,0,6,11,9,10,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206956 : Forces 13 101 12 [1,3,0,0,6,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step298511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298512⟩, step298513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206957 : Forces 13 101 12 [1,3,0,0,6,0,9,10,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131660 : Forces 13 101 11 [1,3,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step206953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206954⟩, step206955⟩, True.intro⟩, step206956⟩, True.intro⟩, True.intro⟩, step206957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206958 : Forces 13 101 12 [1,3,0,0,6,0,9,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206959 : Forces 13 101 12 [1,3,11,0,6,0,9,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298515 : Forces 13 101 13 [1,3,0,11,6,0,9,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step298516 : Forces 13 101 13 [1,3,12,11,6,0,9,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298517 : Forces 13 101 13 [1,3,0,11,6,12,9,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step416900 : Forces 13 101 15 [1,3,0,11,6,0,9,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416901 : Forces 13 101 15 [1,3,14,11,6,0,9,12,10,8,5,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step416902 : Forces 13 101 15 [1,3,0,11,6,14,9,12,10,8,5,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step374815 : Forces 13 101 14 [1,3,0,11,6,0,9,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step416900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416901⟩, True.intro⟩, True.intro⟩, step416902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298518 : Forces 13 101 13 [1,3,0,11,6,0,9,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374815
  decide +kernel

theorem step206960 : Forces 13 101 12 [1,3,0,11,6,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step298515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298516⟩, True.intro⟩, True.intro⟩, step298517⟩, True.intro⟩, step298518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298519 : Forces 13 101 13 [1,3,0,0,6,11,9,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step298520 : Forces 13 101 13 [1,3,12,0,6,11,9,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298521 : Forces 13 101 13 [1,3,0,12,6,11,9,0,10,8,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step298522 : Forces 13 101 13 [1,3,0,0,6,11,9,12,10,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step206961 : Forces 13 101 12 [1,3,0,0,6,11,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step298519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298520⟩, step298521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298523 : Forces 13 101 13 [1,3,0,0,6,0,9,11,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298524 : Forces 13 101 13 [1,3,12,0,6,0,9,11,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298525 : Forces 13 101 13 [1,3,0,12,6,0,9,11,10,8,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step298526 : Forces 13 101 13 [1,3,0,0,6,12,9,11,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step206962 : Forces 13 101 12 [1,3,0,0,6,0,9,11,10,8,5,2] [] Required := by
  refine splitGap ?_ step298523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298524⟩, step298525⟩, True.intro⟩, step298526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131661 : Forces 13 101 11 [1,3,0,0,6,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step206958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206959⟩, step206960⟩, True.intro⟩, step206961⟩, True.intro⟩, step206962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72541 : Forces 13 101 10 [1,3,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step131656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131657⟩, step131658⟩, True.intro⟩, step131659⟩, True.intro⟩, step131660⟩, step131661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131662 : Forces 13 101 11 [1,3,0,0,6,0,0,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step131663 : Forces 13 101 11 [1,3,10,0,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step206963 : Forces 13 101 12 [1,3,0,10,6,0,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step206964 : Forces 13 101 12 [1,3,11,10,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298527 : Forces 13 101 13 [1,3,0,10,6,11,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298528 : Forces 13 101 13 [1,3,12,10,6,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416903 : Forces 13 101 15 [1,3,0,10,6,11,12,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416904 : Forces 13 101 15 [1,3,14,10,6,11,12,9,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step416905 : Forces 13 101 15 [1,3,0,10,6,11,12,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step374816 : Forces 13 101 14 [1,3,0,10,6,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298529 : Forces 13 101 13 [1,3,0,10,6,11,12,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374816
  decide +kernel

theorem step298530 : Forces 13 101 13 [1,3,0,10,6,11,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206965 : Forces 13 101 12 [1,3,0,10,6,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step298527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298529⟩, True.intro⟩, step298530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298531 : Forces 13 101 13 [1,3,0,10,6,0,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298532 : Forces 13 101 13 [1,3,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416906 : Forces 13 101 15 [1,3,0,10,6,12,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416907 : Forces 13 101 15 [1,3,14,10,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step416908 : Forces 13 101 15 [1,3,0,10,6,12,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step374817 : Forces 13 101 14 [1,3,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298533 : Forces 13 101 13 [1,3,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374817
  decide +kernel

theorem step298534 : Forces 13 101 13 [1,3,0,10,6,0,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step206966 : Forces 13 101 12 [1,3,0,10,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step298531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298532⟩, True.intro⟩, True.intro⟩, step298533⟩, True.intro⟩, True.intro⟩, step298534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298535 : Forces 13 101 13 [1,3,0,10,6,0,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step298536 : Forces 13 101 13 [1,3,12,10,6,0,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298537 : Forces 13 101 13 [1,3,0,10,6,12,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step416909 : Forces 13 101 15 [1,3,0,10,6,0,12,9,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416910 : Forces 13 101 15 [1,3,14,10,6,0,12,9,11,8,5,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step416911 : Forces 13 101 15 [1,3,0,10,6,14,12,9,11,8,5,2] [] Required := by
  refine collision 5 7 8 12 26 ?_
  decide +kernel

theorem step374818 : Forces 13 101 14 [1,3,0,10,6,0,12,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step416909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416910⟩, True.intro⟩, True.intro⟩, step416911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298538 : Forces 13 101 13 [1,3,0,10,6,0,12,9,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374818
  decide +kernel

theorem step206967 : Forces 13 101 12 [1,3,0,10,6,0,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step298535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298536⟩, True.intro⟩, True.intro⟩, step298537⟩, step298538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131664 : Forces 13 101 11 [1,3,0,10,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step206963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206964⟩, True.intro⟩, True.intro⟩, step206965⟩, step206966⟩, True.intro⟩, step206967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206968 : Forces 13 101 12 [1,3,0,0,6,10,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step206969 : Forces 13 101 12 [1,3,11,0,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298539 : Forces 13 101 13 [1,3,0,11,6,10,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298540 : Forces 13 101 13 [1,3,12,11,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416912 : Forces 13 101 15 [1,3,0,11,6,10,12,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416913 : Forces 13 101 15 [1,3,14,11,6,10,12,9,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416914 : Forces 13 101 15 [1,3,0,11,6,10,12,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step374819 : Forces 13 101 14 [1,3,0,11,6,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298541 : Forces 13 101 13 [1,3,0,11,6,10,12,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374819
  decide +kernel

theorem step298542 : Forces 13 101 13 [1,3,0,11,6,10,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206970 : Forces 13 101 12 [1,3,0,11,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step298539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298541⟩, True.intro⟩, step298542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298543 : Forces 13 101 13 [1,3,0,0,6,10,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298544 : Forces 13 101 13 [1,3,12,0,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416915 : Forces 13 101 15 [1,3,0,12,6,10,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416916 : Forces 13 101 15 [1,3,14,12,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step416917 : Forces 13 101 15 [1,3,0,12,6,10,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step374820 : Forces 13 101 14 [1,3,0,12,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298545 : Forces 13 101 13 [1,3,0,12,6,10,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374820
  decide +kernel

theorem step298546 : Forces 13 101 13 [1,3,0,0,6,10,11,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step206971 : Forces 13 101 12 [1,3,0,0,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step298543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298544⟩, step298545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298547 : Forces 13 101 13 [1,3,0,0,6,10,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298548 : Forces 13 101 13 [1,3,12,0,6,10,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298549 : Forces 13 101 13 [1,3,0,12,6,10,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step298550 : Forces 13 101 13 [1,3,0,0,6,10,12,9,11,8,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step206972 : Forces 13 101 12 [1,3,0,0,6,10,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step298547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298548⟩, step298549⟩, True.intro⟩, True.intro⟩, step298550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131665 : Forces 13 101 11 [1,3,0,0,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step206968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206969⟩, step206970⟩, True.intro⟩, True.intro⟩, step206971⟩, True.intro⟩, step206972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206973 : Forces 13 101 12 [1,3,0,0,6,0,10,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step206974 : Forces 13 101 12 [1,3,11,0,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298551 : Forces 13 101 13 [1,3,0,11,6,0,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298552 : Forces 13 101 13 [1,3,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416918 : Forces 13 101 15 [1,3,0,11,6,12,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416919 : Forces 13 101 15 [1,3,14,11,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step416920 : Forces 13 101 15 [1,3,0,11,6,12,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374821 : Forces 13 101 14 [1,3,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298553 : Forces 13 101 13 [1,3,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374821
  decide +kernel

theorem step416921 : Forces 13 101 15 [1,3,0,11,6,0,10,9,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416922 : Forces 13 101 15 [1,3,14,11,6,0,10,9,12,8,5,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step416923 : Forces 13 101 15 [1,3,0,11,6,14,10,9,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step374822 : Forces 13 101 14 [1,3,0,11,6,0,10,9,12,8,5,2] [] Required := by
  refine splitGap ?_ step416921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416922⟩, True.intro⟩, True.intro⟩, step416923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298554 : Forces 13 101 13 [1,3,0,11,6,0,10,9,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374822
  decide +kernel

theorem step206975 : Forces 13 101 12 [1,3,0,11,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step298551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298552⟩, True.intro⟩, True.intro⟩, step298553⟩, True.intro⟩, True.intro⟩, step298554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298555 : Forces 13 101 13 [1,3,0,0,6,11,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298556 : Forces 13 101 13 [1,3,12,0,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416924 : Forces 13 101 15 [1,3,0,12,6,11,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416925 : Forces 13 101 15 [1,3,14,12,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step416926 : Forces 13 101 15 [1,3,0,12,6,11,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step374823 : Forces 13 101 14 [1,3,0,12,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step416924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298557 : Forces 13 101 13 [1,3,0,12,6,11,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374823
  decide +kernel

theorem step298558 : Forces 13 101 13 [1,3,0,0,6,11,10,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step206976 : Forces 13 101 12 [1,3,0,0,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step298555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298556⟩, step298557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206977 : Forces 13 101 12 [1,3,0,0,6,0,10,9,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131666 : Forces 13 101 11 [1,3,0,0,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step206973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206974⟩, step206975⟩, True.intro⟩, step206976⟩, True.intro⟩, True.intro⟩, step206977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206978 : Forces 13 101 12 [1,3,0,0,6,0,0,9,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step206979 : Forces 13 101 12 [1,3,11,0,6,0,0,9,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step298559 : Forces 13 101 13 [1,3,0,11,6,0,0,9,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step298560 : Forces 13 101 13 [1,3,12,11,6,0,0,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298561 : Forces 13 101 13 [1,3,0,11,6,12,0,9,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step416927 : Forces 13 101 15 [1,3,0,11,6,0,12,9,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416928 : Forces 13 101 15 [1,3,14,11,6,0,12,9,10,8,5,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step416929 : Forces 13 101 15 [1,3,0,11,6,14,12,9,10,8,5,2] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step374824 : Forces 13 101 14 [1,3,0,11,6,0,12,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step416927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416928⟩, True.intro⟩, True.intro⟩, step416929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298562 : Forces 13 101 13 [1,3,0,11,6,0,12,9,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374824
  decide +kernel

theorem step206980 : Forces 13 101 12 [1,3,0,11,6,0,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step298559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298560⟩, True.intro⟩, True.intro⟩, step298561⟩, step298562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298563 : Forces 13 101 13 [1,3,0,0,6,11,0,9,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298564 : Forces 13 101 13 [1,3,12,0,6,11,0,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298565 : Forces 13 101 13 [1,3,0,12,6,11,0,9,10,8,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step298566 : Forces 13 101 13 [1,3,0,0,6,11,12,9,10,8,5,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step206981 : Forces 13 101 12 [1,3,0,0,6,11,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step298563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298564⟩, step298565⟩, True.intro⟩, True.intro⟩, step298566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298567 : Forces 13 101 13 [1,3,0,0,6,0,11,9,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298568 : Forces 13 101 13 [1,3,12,0,6,0,11,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298569 : Forces 13 101 13 [1,3,0,12,6,0,11,9,10,8,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step298570 : Forces 13 101 13 [1,3,0,0,6,12,11,9,10,8,5,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step206982 : Forces 13 101 12 [1,3,0,0,6,0,11,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step298567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298568⟩, step298569⟩, True.intro⟩, step298570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131667 : Forces 13 101 11 [1,3,0,0,6,0,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step206978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206979⟩, step206980⟩, True.intro⟩, step206981⟩, step206982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72542 : Forces 13 101 10 [1,3,0,0,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131663⟩, step131664⟩, True.intro⟩, step131665⟩, step131666⟩, True.intro⟩, step131667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131668 : Forces 13 101 11 [1,3,0,0,6,0,0,0,9,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step131669 : Forces 13 101 11 [1,3,10,0,6,0,0,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step206983 : Forces 13 101 12 [1,3,0,10,6,0,0,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step206984 : Forces 13 101 12 [1,3,11,10,6,0,0,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step206985 : Forces 13 101 12 [1,3,0,10,6,11,0,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step298571 : Forces 13 101 13 [1,3,0,10,6,0,11,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step298572 : Forces 13 101 13 [1,3,12,10,6,0,11,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416930 : Forces 13 101 15 [1,3,0,10,6,12,11,0,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step416931 : Forces 13 101 15 [1,3,14,10,6,12,11,0,9,8,5,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step416932 : Forces 13 101 15 [1,3,0,10,6,12,11,14,9,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step374825 : Forces 13 101 14 [1,3,0,10,6,12,11,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step416930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298573 : Forces 13 101 13 [1,3,0,10,6,12,11,0,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374825
  decide +kernel

theorem step416933 : Forces 13 101 15 [1,3,0,10,6,0,11,12,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416934 : Forces 13 101 15 [1,3,14,10,6,0,11,12,9,8,5,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step450627 : Forces 13 101 19 [1,3,0,10,6,14,11,12,9,8,5,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450628 : Forces 13 101 19 [1,3,18,10,6,14,11,12,9,8,5,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step449749 : Forces 13 101 18 [1,3,0,10,6,14,11,12,9,8,5,2] [] Required := by
  refine splitGap ?_ step450627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446229 : Forces 13 101 17 [1,3,0,10,6,14,11,12,9,8,5,2] [] Required := by
  refine advance 8 10 ?_ step449749
  decide +kernel

theorem step437681 : Forces 13 101 16 [1,3,0,10,6,14,11,12,9,8,5,2] [] Required := by
  refine advance 3 5 ?_ step446229
  decide +kernel

theorem step416935 : Forces 13 101 15 [1,3,0,10,6,14,11,12,9,8,5,2] [] Required := by
  refine advance 9 12 ?_ step437681
  decide +kernel

theorem step374826 : Forces 13 101 14 [1,3,0,10,6,0,11,12,9,8,5,2] [] Required := by
  refine splitGap ?_ step416933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416934⟩, True.intro⟩, True.intro⟩, step416935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298574 : Forces 13 101 13 [1,3,0,10,6,0,11,12,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374826
  decide +kernel

theorem step206986 : Forces 13 101 12 [1,3,0,10,6,0,11,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step298571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298572⟩, True.intro⟩, True.intro⟩, step298573⟩, True.intro⟩, step298574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298575 : Forces 13 101 13 [1,3,0,10,6,0,0,11,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step298576 : Forces 13 101 13 [1,3,12,10,6,0,0,11,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step298577 : Forces 13 101 13 [1,3,0,10,6,12,0,11,9,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step416936 : Forces 13 101 15 [1,3,0,10,6,0,12,11,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step416937 : Forces 13 101 15 [1,3,14,10,6,0,12,11,9,8,5,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step416938 : Forces 13 101 15 [1,3,0,10,6,14,12,11,9,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step374827 : Forces 13 101 14 [1,3,0,10,6,0,12,11,9,8,5,2] [] Required := by
  refine splitGap ?_ step416936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416937⟩, True.intro⟩, True.intro⟩, step416938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298578 : Forces 13 101 13 [1,3,0,10,6,0,12,11,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step374827
  decide +kernel

theorem step206987 : Forces 13 101 12 [1,3,0,10,6,0,0,11,9,8,5,2] [] Required := by
  refine splitGap ?_ step298575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298576⟩, True.intro⟩, True.intro⟩, step298577⟩, step298578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131670 : Forces 13 101 11 [1,3,0,10,6,0,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step206983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206984⟩, True.intro⟩, True.intro⟩, step206985⟩, step206986⟩, step206987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131671 : Forces 13 101 11 [1,3,0,0,6,10,0,0,9,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x2688e730b1c318818c2),(1,p 0x111ce71618c6)] ?_
  decide +kernel

theorem step206988 : Forces 13 101 12 [1,3,0,0,6,0,10,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206989 : Forces 13 101 12 [1,3,11,0,6,0,10,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step206990 : Forces 13 101 12 [1,3,0,11,6,0,10,0,9,8,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206991 : Forces 13 101 12 [1,3,0,0,6,11,10,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step206992 : Forces 13 101 12 [1,3,0,0,6,0,10,11,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step131672 : Forces 13 101 11 [1,3,0,0,6,0,10,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step206988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206989⟩, step206990⟩, True.intro⟩, step206991⟩, True.intro⟩, step206992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206993 : Forces 13 101 12 [1,3,0,0,6,0,0,10,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step206994 : Forces 13 101 12 [1,3,11,0,6,0,0,10,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step206995 : Forces 13 101 12 [1,3,0,11,6,0,0,10,9,8,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206996 : Forces 13 101 12 [1,3,0,0,6,11,0,10,9,8,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step206997 : Forces 13 101 12 [1,3,0,0,6,0,11,10,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step131673 : Forces 13 101 11 [1,3,0,0,6,0,0,10,9,8,5,2] [] Required := by
  refine splitGap ?_ step206993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206994⟩, step206995⟩, True.intro⟩, step206996⟩, step206997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72543 : Forces 13 101 10 [1,3,0,0,6,0,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step131668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131669⟩, step131670⟩, True.intro⟩, step131671⟩, step131672⟩, step131673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33647 : Forces 13 101 9 [1,3,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step72537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72538⟩, step72539⟩, True.intro⟩, step72540⟩, step72541⟩, step72542⟩, step72543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33648 : Forces 13 101 9 [1,3,0,0,0,6,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33649 : Forces 13 101 9 [1,3,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x154d11ce7162108)] ?_
  decide +kernel

end Pure13L101
